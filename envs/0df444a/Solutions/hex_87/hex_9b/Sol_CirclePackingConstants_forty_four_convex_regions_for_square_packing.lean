-- Prove2me | solution 1 for CirclePackingConstants.forty_four_convex_regions_for_square_packing
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:54:08.317164+00:00
-- url     : https://prove2.me/submissions/31d663f5-584c-4ec9-b3e9-9692d1ac1b1e

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace CirclePackingPolygonCover

abbrev ZPoint := ℤ × ℤ
abbrev Point := ℝ × ℝ
abbrev Edge := ZPoint × ZPoint
abbrev Cells := Array (List ZPoint)

def realPt (p : ZPoint) : Point := (p.1,p.2)
def mix (t : ℝ) (p q : Point) : Point :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

inductive Inside (v : List ZPoint) : Point → Prop
  | vertex (p : ZPoint) (h : p ∈ v) : Inside v (realPt p)
  | segment {p q : Point} (hp : Inside v p) (hq : Inside v q) (t : ℝ)
      (low : 0≤ t) (high : t≤1) : Inside v (mix t p q)

def Safe (d h : ℝ) (p q : Point) := ∀ u v : ℝ,
  (u=h ∨ u= -h) → (v=h ∨ v= -h) →
  (p.1-q.1+u)^2+(p.2-q.2+v)^2≤ d^2

private theorem weighted_squares (t a b : ℝ) (low : 0≤ t) (high : t≤1) :
    ((1-t)*a+t*b)^2 ≤ (1-t)*a^2+t*b^2 := by
  nlinarith only [mul_nonneg (mul_nonneg low (sub_nonneg.mpr high)) (sq_nonneg (a-b))]

private theorem safe_mix {d h : ℝ} {p q v : Point} (pSafe : Safe d h p v)
    (qSafe : Safe d h q v) (t : ℝ) (low : 0≤ t) (high : t≤1) : Safe d h (mix t p q) v := by
  intro x y hx hy
  have xbound := weighted_squares t (p.1-v.1+x) (q.1-v.1+x) low high
  have ybound := weighted_squares t (p.2-v.2+y) (q.2-v.2+y) low high
  have h1 := mul_le_mul_of_nonneg_left (pSafe x y hx hy) (sub_nonneg.mpr high)
  have h2 := mul_le_mul_of_nonneg_left (qSafe x y hx hy) low
  dsimp [mix]
  nlinarith only [xbound,ybound,h1,h2]

private theorem safe_symm {d h : ℝ} {p q : Point} (s : Safe d h p q) : Safe d h q p := by
  intro u v hu hv
  have opp {a : ℝ} (ha : a=h ∨ a= -h) : -a=h ∨ -a= -h := by
    rcases ha with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  nlinarith only [s (-u) (-v) (opp hu) (opp hv)]

def verticesFit (d h : ℤ) (poly : List ZPoint) := poly.all fun p => poly.all fun q =>
  decide ((|p.1-q.1|+h)^2+(|p.2-q.2|+h)^2≤ d^2)

theorem inside_safe {d h : ℤ} {poly : List ZPoint} (pos : 0≤ h)
    (checked : verticesFit d h poly=true) {p q : Point} (hp : Inside poly p) (hq : Inside poly q) :
    Safe d h p q := by
  have pair (a b : ZPoint) (ha : a∈poly) (hb : b∈poly) : Safe d h (realPt a) (realPt b) := by
    have z := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb)
    have realBound : (|(a.1:ℝ)-b.1|+h)^2+(|(a.2:ℝ)-b.2|+h)^2≤ (d:ℝ)^2 := by exact_mod_cast z
    have hh : (0:ℝ)≤ h := by exact_mod_cast pos
    intro u v hu hv
    have delta (a b z : ℝ) (hz : z=h ∨ z= -(h:ℝ)) :
        (a-b+z)^2≤ (|a-b|+h)^2 := by
      have absz : |z|=(h:ℝ) := by rcases hz with rfl | rfl <;> simp [abs_of_nonneg hh]
      have add := abs_add_le (a-b) z
      rw [absz] at add
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) add 2
    exact (add_le_add (delta a.1 b.1 u hu) (delta a.2 b.2 v hv)).trans realBound
  induction hp with
  | vertex a ha =>
    apply safe_symm
    induction hq with
    | vertex b hb => exact pair b a hb ha
    | segment _ _ t lo hi left right => exact safe_mix left right t lo hi
  | segment _ _ t lo hi left right => exact safe_mix left right t lo hi

theorem safe_rounded {d h : ℝ} {p q : Point} (s : Safe d h p q) :
    (|p.1-q.1|+h)^2+(|p.2-q.2|+h)^2≤ d^2 := by
  rcases le_total 0 (p.1-q.1) with hx|hx <;> rcases le_total 0 (p.2-q.2) with hy|hy
  · simpa only [abs_of_nonneg hx,abs_of_nonneg hy] using s h h (.inl rfl) (.inl rfl)
  · rw [abs_of_nonneg hx,abs_of_nonpos hy]
    nlinarith only [s h (-h) (.inl rfl) (.inr rfl)]
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]
    nlinarith only [s (-h) h (.inr rfl) (.inl rfl)]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    nlinarith only [s (-h) (-h) (.inr rfl) (.inr rfl)]

noncomputable def crossPt (e : Edge) (x : ℝ) : Point :=
  mix ((x-e.1.1)/(e.2.1-e.1.1)) (realPt e.1) (realPt e.2)

abbrev spans (l r : ℤ) (e : Edge) := e.1.1≤ l ∧ r≤ e.2.1

private theorem cross_info {p : List ZPoint} {e : Edge} {l r : ℤ} {x : ℝ}
    (width : l< r) (valid : spans l r e) (lo : l≤ x) (hi : x≤ r)
    (one : e.1∈p) (two : e.2∈p) :
    (crossPt e x).1=x ∧ Inside p (crossPt e x) := by
  have p0 : (e.1.1:ℝ)≤ l := by exact_mod_cast valid.1
  have p1 : (r:ℝ)≤ e.2.1 := by exact_mod_cast valid.2
  have w : (l:ℝ)< r := by exact_mod_cast width
  have pos : 0< (e.2.1:ℝ)-e.1.1 := by linarith
  constructor
  · dsimp [crossPt,mix,realPt]
    field_simp
    <;> first | ring | linarith
  · apply Inside.segment (.vertex _ one) (.vertex _ two)
    · exact div_nonneg (by linarith) pos.le
    · exact (div_le_one pos).mpr (by linarith)

private theorem between {p : List ZPoint} {a b : Point} {x y : ℝ}
    (oa : Inside p a) (ob : Inside p b) (ax : a.1=x) (bx : b.1=x)
    (lo : a.2≤ y) (hi : y≤ b.2) : Inside p (x,y) := by
  by_cases eq : b.2=a.2
  · have ya : a.2=y := by linarith
    rwa [←ax,←ya,Prod.eta]
  · have gap : 0< b.2-a.2 := by rcases lt_or_gt_of_ne eq with h|h <;> linarith
    let t := (y-a.2)/(b.2-a.2)
    have ht : 0≤ t := div_nonneg (sub_nonneg.mpr lo) gap.le
    have ht' : t≤1 := (div_le_one gap).mpr (by linarith)
    have equality : mix t a b=(x,y) := by
      apply Prod.ext
      · dsimp [mix]; rw [ax,bx]; ring
      · dsimp [mix,t]; field_simp <;> first | ring | linarith
    exact equality ▸ Inside.segment oa ob t ht ht'

private theorem horizontal (e : Edge) (x : ℝ) {B : ℤ} (h1 : e.1.2=B) (h2 : e.2.2=B) :
    (crossPt e x).2=B := by dsimp [crossPt,mix,realPt]; rw [h1,h2]; ring

def rowOK (cells : Cells) (l r : ℤ) (i : ℕ) (a b : Edge) : Bool :=
  match cells[i]? with
  | none => false
  | some poly => decide (spans l r a ∧ spans l r b ∧
      a.1∈poly ∧ a.2∈poly ∧ b.1∈poly ∧ b.2∈poly)

inductive Route
  | last (cell : ℕ) (top : Edge)
  | step (cell : ℕ) (next : Edge) (rest : Route)

def Route.check (cells : Cells) (l r B : ℤ) (a : Edge) : Route → Bool
  | .last i top => rowOK cells l r i a top && decide (top.1.2=B ∧ top.2.2=B)
  | .step i next tail => rowOK cells l r i a next && tail.check cells l r B next

def Covered (cells : Cells) (x y : ℝ) := ∃ i : Fin cells.size, Inside cells[i.val] (x,y)

private theorem row_sound {cells : Cells} {l r : ℤ} (width : l< r) {i : ℕ} {a b : Edge}
    (ok : rowOK cells l r i a b=true) {x y : ℝ} (lo : l≤ x) (hi : x≤ r)
    (start : (crossPt a x).2≤ y) (stop : y≤ (crossPt b x).2) : Covered cells x y := by
  cases get : cells[i]? with
  | none => simp [rowOK,get] at ok
  | some poly =>
    simp only [rowOK,get,decide_eq_true_eq] at ok
    obtain ⟨fit,val⟩ := Array.getElem?_eq_some_iff.mp get
    obtain ⟨ax,ain⟩ := cross_info width ok.1 lo hi ok.2.2.1 ok.2.2.2.1
    obtain ⟨bx,bin⟩ := cross_info width ok.2.1 lo hi ok.2.2.2.2.1 ok.2.2.2.2.2
    refine ⟨⟨i,fit⟩,?_⟩
    rw [val]
    exact between ain bin ax bx start stop

theorem Route.sound {cells : Cells} {l r B : ℤ} (width : l< r) (route : Route) {a : Edge}
    (ok : route.check cells l r B a=true) {x y : ℝ} (lo : l≤ x) (hi : x≤ r)
    (start : (crossPt a x).2≤ y) (bound : y≤ B) : Covered cells x y := by
  induction route generalizing a with
  | last i top =>
    simp only [Route.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact row_sound width ok.1 lo hi start ((horizontal top x ok.2.1 ok.2.2).symm ▸ bound)
  | step i e rest ih =>
    simp only [Route.check,Bool.and_eq_true] at ok
    rcases le_total y (crossPt e x).2 with h|h
    · exact row_sound width ok.1 lo hi start h
    · exact ih ok.2 h

theorem slab_sound {cells : Cells} {l r B : ℤ} (route : Route) (a : Edge)
    (ok : decide (l< r ∧ a.1.2=0 ∧ a.2.2=0) && route.check cells l r B a=true)
    {x y : ℝ} (lo : l≤ x) (hi : x≤ r) (ylo : 0≤ y) (yhi : y≤ B) : Covered cells x y := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  apply route.sound ok.1.1 ok.2 lo hi _ yhi
  simpa only [horizontal a x ok.1.2.1 ok.1.2.2,Int.cast_zero] using ylo

end CirclePackingPolygonCover

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open CirclePackingPolygonCover
namespace CirclePackingPolygonData
private def v0 : ZPoint := (0,0)
private def v1 : ZPoint := (0,191292)
private def v2 : ZPoint := (0,584249)
private def v3 : ZPoint := (0,907911)
private def v4 : ZPoint := (0,1300868)
private def v5 : ZPoint := (0,1487633)
private def v6 : ZPoint := (0,1701892)
private def v7 : ZPoint := (0,1966080)
private def v8 : ZPoint := (153498,548572)
private def v9 : ZPoint := (153740,939321)
private def v10 : ZPoint := (215553,1170685)
private def v11 : ZPoint := (225280,302592)
private def v12 : ZPoint := (254445,1188316)
private def v13 : ZPoint := (280566,632929)
private def v14 : ZPoint := (290753,1966080)
private def v15 : ZPoint := (293375,1734399)
private def v16 : ZPoint := (310164,241107)
private def v17 : ZPoint := (326897,802139)
private def v18 : ZPoint := (337840,1501380)
private def v19 : ZPoint := (343148,0)
private def v20 : ZPoint := (354880,1656183)
private def v21 : ZPoint := (361057,1454251)
private def v22 : ZPoint := (486348,350301)
private def v23 : ZPoint := (505856,926720)
private def v24 : ZPoint := (509281,1093687)
private def v25 : ZPoint := (512000,546816)
private def v26 : ZPoint := (596331,1966080)
private def v27 : ZPoint := (609324,1356866)
private def v28 : ZPoint := (618656,1749706)
private def v29 : ZPoint := (620329,0)
private def v30 : ZPoint := (639407,792881)
private def v31 : ZPoint := (640023,1786201)
private def v32 : ZPoint := (647392,1185752)
private def v33 : ZPoint := (668510,220175)
private def v34 : ZPoint := (671304,613121)
private def v35 : ZPoint := (729180,1536755)
private def v36 : ZPoint := (801819,1150613)
private def v37 : ZPoint := (822480,541668)
private def v38 : ZPoint := (822618,331502)
private def v39 : ZPoint := (857626,923619)
private def v40 : ZPoint := (897035,1489086)
private def v41 : ZPoint := (948264,216325)
private def v42 : ZPoint := (970631,1846651)
private def v43 : ZPoint := (983624,1237437)
private def v44 : ZPoint := (985767,607465)
private def v45 : ZPoint := (988781,844517)
private def v46 : ZPoint := (989288,1966080)
private def v47 : ZPoint := (993871,0)
private def v48 : ZPoint := (996660,1365633)
private def v49 : ZPoint := (1011514,1758300)
private def v50 : ZPoint := (1119232,570045)
private def v51 : ZPoint := (1146469,962040)
private def v52 : ZPoint := (1157894,352157)
private def v53 : ZPoint := (1192706,1110607)
private def v54 : ZPoint := (1246304,1668967)
private def v55 : ZPoint := (1275105,1489087)
private def v56 : ZPoint := (1276199,0)
private def v57 : ZPoint := (1306909,833749)
private def v58 : ZPoint := (1312189,621483)
private def v59 : ZPoint := (1313419,228528)
private def v60 : ZPoint := (1334659,1778829)
private def v61 : ZPoint := (1344931,1966080)
private def v62 : ZPoint := (1347298,1386083)
private def v63 : ZPoint := (1362621,1222703)
private def v64 : ZPoint := (1408983,314836)
private def v65 : ZPoint := (1489589,553548)
private def v66 : ZPoint := (1489991,1152658)
private def v67 : ZPoint := (1538736,939028)
private def v68 : ZPoint := (1607451,580752)
private def v69 : ZPoint := (1611126,1677163)
private def v70 : ZPoint := (1612264,1526038)
private def v71 : ZPoint := (1621140,188042)
private def v72 : ZPoint := (1632968,0)
private def v73 : ZPoint := (1645875,828832)
private def v74 : ZPoint := (1661220,1746832)
private def v75 : ZPoint := (1680029,1966080)
private def v76 : ZPoint := (1699844,1411041)
private def v77 : ZPoint := (1702253,1217690)
private def v78 : ZPoint := (1712640,880896)
private def v79 : ZPoint := (1731840,506624)
private def v80 : ZPoint := (1755136,307200)
private def v81 : ZPoint := (1881955,1124973)
private def v82 : ZPoint := (1966080,0)
private def v83 : ZPoint := (1966080,208268)
private def v84 : ZPoint := (1966080,601225)
private def v85 : ZPoint := (1966080,741176)
private def v86 : ZPoint := (1966080,1129670)
private def v87 : ZPoint := (1966080,1508770)
private def v88 : ZPoint := (1966080,1696808)
private def v89 : ZPoint := (1966080,1966080)
private def p0 : List ZPoint := [v0,v19,v16,v11,v1]
private def p1 : List ZPoint := [v16,v19,v29,v33,v22]
private def p2 : List ZPoint := [v29,v47,v41,v38,v33]
private def p3 : List ZPoint := [v41,v47,v56,v59,v52]
private def p4 : List ZPoint := [v56,v72,v71,v64,v59]
private def p5 : List ZPoint := [v71,v72,v82,v83,v80]
private def p6 : List ZPoint := [v1,v11,v8,v2]
private def p7 : List ZPoint := [v8,v11,v16,v22,v25,v13]
private def p8 : List ZPoint := [v22,v33,v38,v37,v34,v25]
private def p9 : List ZPoint := [v37,v38,v41,v52,v50,v44]
private def p10 : List ZPoint := [v50,v52,v59,v64,v65,v58]
private def p11 : List ZPoint := [v64,v71,v80,v79,v68,v65]
private def p12 : List ZPoint := [v79,v80,v83,v84]
private def p13 : List ZPoint := [v2,v8,v13,v17,v9,v3]
private def p14 : List ZPoint := [v13,v25,v34,v30,v23,v17]
private def p15 : List ZPoint := [v30,v34,v37,v44,v45,v39]
private def p16 : List ZPoint := [v44,v50,v58,v57,v51,v45]
private def p17 : List ZPoint := [v57,v58,v65,v68,v73,v67]
private def p18 : List ZPoint := [v68,v79,v84,v85,v78,v73]
private def p19 : List ZPoint := [v3,v9,v10,v4]
private def p20 : List ZPoint := [v9,v17,v23,v24,v12,v10]
private def p21 : List ZPoint := [v23,v30,v39,v36,v32,v24]
private def p22 : List ZPoint := [v36,v39,v45,v51,v53,v43]
private def p23 : List ZPoint := [v51,v57,v67,v66,v63,v53]
private def p24 : List ZPoint := [v66,v67,v73,v78,v81,v77]
private def p25 : List ZPoint := [v78,v85,v86,v81]
private def p26 : List ZPoint := [v4,v10,v12,v21,v18,v5]
private def p27 : List ZPoint := [v12,v24,v32,v27,v21]
private def p28 : List ZPoint := [v27,v32,v36,v43,v48,v40,v35]
private def p29 : List ZPoint := [v43,v53,v63,v62,v55,v48]
private def p30 : List ZPoint := [v62,v63,v66,v77,v76,v70]
private def p31 : List ZPoint := [v76,v77,v81,v86,v87]
private def p32 : List ZPoint := [v5,v18,v20,v15,v6]
private def p33 : List ZPoint := [v18,v21,v27,v35,v28,v20]
private def p34 : List ZPoint := [v28,v35,v40,v49,v42,v31]
private def p35 : List ZPoint := [v40,v48,v55,v54,v49]
private def p36 : List ZPoint := [v54,v55,v62,v70,v69,v60]
private def p37 : List ZPoint := [v69,v70,v76,v87,v88,v74]
private def p38 : List ZPoint := [v6,v15,v14,v7]
private def p39 : List ZPoint := [v14,v15,v20,v28,v31,v26]
private def p40 : List ZPoint := [v26,v31,v42,v46]
private def p41 : List ZPoint := [v42,v49,v54,v60,v61,v46]
private def p42 : List ZPoint := [v60,v69,v74,v75,v61]
private def p43 : List ZPoint := [v74,v88,v89,v75]
private def cells : Cells := #[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43]
private theorem all_safe : ∀ i : Fin 44, verticesFit 393216 256 cells[i.val]=true := by decide +kernel
private def r0 : Route := Route.step 0 (v1,v11) (Route.step 6 (v2,v8) (Route.step 13 (v3,v9) (Route.step 19 (v4,v10) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14)))))))
private theorem slab0 {x y : ℝ} (lo : 0≤ x) (hi : x≤153498) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=0) (r:=153498) (B:=1966080) r0 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r1 : Route := Route.step 0 (v1,v11) (Route.step 6 (v8,v11) (Route.step 7 (v8,v13) (Route.step 13 (v3,v9) (Route.step 19 (v4,v10) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14))))))))
private theorem slab1 {x y : ℝ} (lo : 153498≤ x) (hi : x≤153740) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=153498) (r:=153740) (B:=1966080) r1 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r2 : Route := Route.step 0 (v1,v11) (Route.step 6 (v8,v11) (Route.step 7 (v8,v13) (Route.step 13 (v9,v17) (Route.step 20 (v9,v10) (Route.step 19 (v4,v10) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14)))))))))
private theorem slab2 {x y : ℝ} (lo : 153740≤ x) (hi : x≤215553) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=153740) (r:=215553) (B:=1966080) r2 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r3 : Route := Route.step 0 (v1,v11) (Route.step 6 (v8,v11) (Route.step 7 (v8,v13) (Route.step 13 (v9,v17) (Route.step 20 (v10,v12) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14))))))))
private theorem slab3 {x y : ℝ} (lo : 215553≤ x) (hi : x≤225280) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=215553) (r:=225280) (B:=1966080) r3 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r4 : Route := Route.step 0 (v11,v16) (Route.step 7 (v8,v13) (Route.step 13 (v9,v17) (Route.step 20 (v10,v12) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14)))))))
private theorem slab4 {x y : ℝ} (lo : 225280≤ x) (hi : x≤254445) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=225280) (r:=254445) (B:=1966080) r4 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r5 : Route := Route.step 0 (v11,v16) (Route.step 7 (v8,v13) (Route.step 13 (v9,v17) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14))))))))
private theorem slab5 {x y : ℝ} (lo : 254445≤ x) (hi : x≤280566) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=254445) (r:=280566) (B:=1966080) r5 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r6 : Route := Route.step 0 (v11,v16) (Route.step 7 (v13,v25) (Route.step 14 (v13,v17) (Route.step 13 (v9,v17) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.last 38 (v7,v14)))))))))
private theorem slab6 {x y : ℝ} (lo : 280566≤ x) (hi : x≤290753) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=280566) (r:=290753) (B:=1966080) r6 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r7 : Route := Route.step 0 (v11,v16) (Route.step 7 (v13,v25) (Route.step 14 (v13,v17) (Route.step 13 (v9,v17) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v6,v15) (Route.step 38 (v14,v15) (Route.last 39 (v14,v26))))))))))
private theorem slab7 {x y : ℝ} (lo : 290753≤ x) (hi : x≤293375) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=290753) (r:=293375) (B:=1966080) r7 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r8 : Route := Route.step 0 (v11,v16) (Route.step 7 (v13,v25) (Route.step 14 (v13,v17) (Route.step 13 (v9,v17) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v15,v20) (Route.last 39 (v14,v26)))))))))
private theorem slab8 {x y : ℝ} (lo : 293375≤ x) (hi : x≤310164) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=293375) (r:=310164) (B:=1966080) r8 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r9 : Route := Route.step 0 (v16,v19) (Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v13,v17) (Route.step 13 (v9,v17) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v15,v20) (Route.last 39 (v14,v26))))))))))
private theorem slab9 {x y : ℝ} (lo : 310164≤ x) (hi : x≤326897) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=310164) (r:=326897) (B:=1966080) r9 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r10 : Route := Route.step 0 (v16,v19) (Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v5,v18) (Route.step 32 (v15,v20) (Route.last 39 (v14,v26)))))))))
private theorem slab10 {x y : ℝ} (lo : 326897≤ x) (hi : x≤337840) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=326897) (r:=337840) (B:=1966080) r10 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r11 : Route := Route.step 0 (v16,v19) (Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v18,v21) (Route.step 33 (v18,v20) (Route.step 32 (v15,v20) (Route.last 39 (v14,v26))))))))))
private theorem slab11 {x y : ℝ} (lo : 337840≤ x) (hi : x≤343148) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=337840) (r:=343148) (B:=1966080) r11 (v0,v19) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r12 : Route := Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v18,v21) (Route.step 33 (v18,v20) (Route.step 32 (v15,v20) (Route.last 39 (v14,v26)))))))))
private theorem slab12 {x y : ℝ} (lo : 343148≤ x) (hi : x≤354880) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=343148) (r:=354880) (B:=1966080) r12 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r13 : Route := Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v12,v21) (Route.step 26 (v18,v21) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26))))))))
private theorem slab13 {x y : ℝ} (lo : 354880≤ x) (hi : x≤361057) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=354880) (r:=361057) (B:=1966080) r13 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r14 : Route := Route.step 1 (v16,v22) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26)))))))
private theorem slab14 {x y : ℝ} (lo : 361057≤ x) (hi : x≤486348) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=361057) (r:=486348) (B:=1966080) r14 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r15 : Route := Route.step 1 (v22,v33) (Route.step 8 (v22,v25) (Route.step 7 (v13,v25) (Route.step 14 (v17,v23) (Route.step 20 (v12,v24) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26))))))))
private theorem slab15 {x y : ℝ} (lo : 486348≤ x) (hi : x≤505856) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=486348) (r:=505856) (B:=1966080) r15 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r16 : Route := Route.step 1 (v22,v33) (Route.step 8 (v22,v25) (Route.step 7 (v13,v25) (Route.step 14 (v23,v30) (Route.step 21 (v23,v24) (Route.step 20 (v12,v24) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26)))))))))
private theorem slab16 {x y : ℝ} (lo : 505856≤ x) (hi : x≤509281) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=505856) (r:=509281) (B:=1966080) r16 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r17 : Route := Route.step 1 (v22,v33) (Route.step 8 (v22,v25) (Route.step 7 (v13,v25) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26))))))))
private theorem slab17 {x y : ℝ} (lo : 509281≤ x) (hi : x≤512000) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=509281) (r:=512000) (B:=1966080) r17 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r18 : Route := Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.last 39 (v14,v26)))))))
private theorem slab18 {x y : ℝ} (lo : 512000≤ x) (hi : x≤596331) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=512000) (r:=596331) (B:=1966080) r18 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r19 : Route := Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v21,v27) (Route.step 33 (v20,v28) (Route.step 39 (v26,v31) (Route.last 40 (v26,v46))))))))
private theorem slab19 {x y : ℝ} (lo : 596331≤ x) (hi : x≤609324) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=596331) (r:=609324) (B:=1966080) r19 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r20 : Route := Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v27,v32) (Route.step 28 (v27,v35) (Route.step 33 (v20,v28) (Route.step 39 (v26,v31) (Route.last 40 (v26,v46)))))))))
private theorem slab20 {x y : ℝ} (lo : 609324≤ x) (hi : x≤618656) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=609324) (r:=618656) (B:=1966080) r20 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r21 : Route := Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v27,v32) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v28,v31) (Route.step 39 (v26,v31) (Route.last 40 (v26,v46))))))))))
private theorem slab21 {x y : ℝ} (lo : 618656≤ x) (hi : x≤620329) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=618656) (r:=620329) (B:=1966080) r21 (v19,v29) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r22 : Route := Route.step 2 (v29,v33) (Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v23,v30) (Route.step 21 (v24,v32) (Route.step 27 (v27,v32) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v28,v31) (Route.step 39 (v26,v31) (Route.last 40 (v26,v46)))))))))))
private theorem slab22 {x y : ℝ} (lo : 620329≤ x) (hi : x≤639407) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=620329) (r:=639407) (B:=1966080) r22 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r23 : Route := Route.step 2 (v29,v33) (Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v30,v34) (Route.step 15 (v30,v39) (Route.step 21 (v24,v32) (Route.step 27 (v27,v32) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v28,v31) (Route.step 39 (v26,v31) (Route.last 40 (v26,v46))))))))))))
private theorem slab23 {x y : ℝ} (lo : 639407≤ x) (hi : x≤640023) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=639407) (r:=640023) (B:=1966080) r23 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r24 : Route := Route.step 2 (v29,v33) (Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v30,v34) (Route.step 15 (v30,v39) (Route.step 21 (v24,v32) (Route.step 27 (v27,v32) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))))))
private theorem slab24 {x y : ℝ} (lo : 640023≤ x) (hi : x≤647392) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=640023) (r:=647392) (B:=1966080) r24 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r25 : Route := Route.step 2 (v29,v33) (Route.step 1 (v22,v33) (Route.step 8 (v25,v34) (Route.step 14 (v30,v34) (Route.step 15 (v30,v39) (Route.step 21 (v32,v36) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46))))))))))
private theorem slab25 {x y : ℝ} (lo : 647392≤ x) (hi : x≤668510) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=647392) (r:=668510) (B:=1966080) r25 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r26 : Route := Route.step 2 (v33,v38) (Route.step 8 (v25,v34) (Route.step 14 (v30,v34) (Route.step 15 (v30,v39) (Route.step 21 (v32,v36) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))))
private theorem slab26 {x y : ℝ} (lo : 668510≤ x) (hi : x≤671304) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=668510) (r:=671304) (B:=1966080) r26 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r27 : Route := Route.step 2 (v33,v38) (Route.step 8 (v34,v37) (Route.step 15 (v30,v39) (Route.step 21 (v32,v36) (Route.step 28 (v27,v35) (Route.step 33 (v28,v35) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46))))))))
private theorem slab27 {x y : ℝ} (lo : 671304≤ x) (hi : x≤729180) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=671304) (r:=729180) (B:=1966080) r27 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r28 : Route := Route.step 2 (v33,v38) (Route.step 8 (v34,v37) (Route.step 15 (v30,v39) (Route.step 21 (v32,v36) (Route.step 28 (v35,v40) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))
private theorem slab28 {x y : ℝ} (lo : 729180≤ x) (hi : x≤801819) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=729180) (r:=801819) (B:=1966080) r28 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r29 : Route := Route.step 2 (v33,v38) (Route.step 8 (v34,v37) (Route.step 15 (v30,v39) (Route.step 21 (v36,v39) (Route.step 22 (v36,v43) (Route.step 28 (v35,v40) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46))))))))
private theorem slab29 {x y : ℝ} (lo : 801819≤ x) (hi : x≤822480) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=801819) (r:=822480) (B:=1966080) r29 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r30 : Route := Route.step 2 (v33,v38) (Route.step 8 (v37,v38) (Route.step 9 (v37,v44) (Route.step 15 (v30,v39) (Route.step 21 (v36,v39) (Route.step 22 (v36,v43) (Route.step 28 (v35,v40) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))))
private theorem slab30 {x y : ℝ} (lo : 822480≤ x) (hi : x≤822618) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=822480) (r:=822618) (B:=1966080) r30 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r31 : Route := Route.step 2 (v38,v41) (Route.step 9 (v37,v44) (Route.step 15 (v30,v39) (Route.step 21 (v36,v39) (Route.step 22 (v36,v43) (Route.step 28 (v35,v40) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46))))))))
private theorem slab31 {x y : ℝ} (lo : 822618≤ x) (hi : x≤857626) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=822618) (r:=857626) (B:=1966080) r31 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r32 : Route := Route.step 2 (v38,v41) (Route.step 9 (v37,v44) (Route.step 15 (v39,v45) (Route.step 22 (v36,v43) (Route.step 28 (v35,v40) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))
private theorem slab32 {x y : ℝ} (lo : 857626≤ x) (hi : x≤897035) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=857626) (r:=897035) (B:=1966080) r32 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r33 : Route := Route.step 2 (v38,v41) (Route.step 9 (v37,v44) (Route.step 15 (v39,v45) (Route.step 22 (v36,v43) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46))))))))
private theorem slab33 {x y : ℝ} (lo : 897035≤ x) (hi : x≤948264) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=897035) (r:=948264) (B:=1966080) r33 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r34 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v37,v44) (Route.step 15 (v39,v45) (Route.step 22 (v36,v43) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v31,v42) (Route.last 40 (v26,v46)))))))))
private theorem slab34 {x y : ℝ} (lo : 948264≤ x) (hi : x≤970631) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=948264) (r:=970631) (B:=1966080) r34 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r35 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v37,v44) (Route.step 15 (v39,v45) (Route.step 22 (v36,v43) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.step 41 (v42,v46) (Route.last 40 (v26,v46))))))))))
private theorem slab35 {x y : ℝ} (lo : 970631≤ x) (hi : x≤983624) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=970631) (r:=983624) (B:=1966080) r35 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r36 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v37,v44) (Route.step 15 (v39,v45) (Route.step 22 (v43,v53) (Route.step 29 (v43,v48) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.step 41 (v42,v46) (Route.last 40 (v26,v46)))))))))))
private theorem slab36 {x y : ℝ} (lo : 983624≤ x) (hi : x≤985767) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=983624) (r:=985767) (B:=1966080) r36 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r37 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v44,v45) (Route.step 15 (v39,v45) (Route.step 22 (v43,v53) (Route.step 29 (v43,v48) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.step 41 (v42,v46) (Route.last 40 (v26,v46))))))))))))
private theorem slab37 {x y : ℝ} (lo : 985767≤ x) (hi : x≤988781) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=985767) (r:=988781) (B:=1966080) r37 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r38 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v43,v48) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.step 41 (v42,v46) (Route.last 40 (v26,v46)))))))))))
private theorem slab38 {x y : ℝ} (lo : 988781≤ x) (hi : x≤989288) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=988781) (r:=989288) (B:=1966080) r38 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r39 : Route := Route.step 2 (v41,v47) (Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v43,v48) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.last 41 (v46,v61))))))))))
private theorem slab39 {x y : ℝ} (lo : 989288≤ x) (hi : x≤993871) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=989288) (r:=993871) (B:=1966080) r39 (v29,v47) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r40 : Route := Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v43,v48) (Route.step 28 (v40,v48) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.last 41 (v46,v61)))))))))
private theorem slab40 {x y : ℝ} (lo : 993871≤ x) (hi : x≤996660) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=993871) (r:=996660) (B:=1966080) r40 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r41 : Route := Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v48,v55) (Route.step 35 (v40,v49) (Route.step 34 (v42,v49) (Route.last 41 (v46,v61))))))))
private theorem slab41 {x y : ℝ} (lo : 996660≤ x) (hi : x≤1011514) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=996660) (r:=1011514) (B:=1966080) r41 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r42 : Route := Route.step 3 (v41,v52) (Route.step 9 (v44,v50) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v48,v55) (Route.step 35 (v49,v54) (Route.last 41 (v46,v61)))))))
private theorem slab42 {x y : ℝ} (lo : 1011514≤ x) (hi : x≤1119232) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1011514) (r:=1119232) (B:=1966080) r42 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r43 : Route := Route.step 3 (v41,v52) (Route.step 9 (v50,v52) (Route.step 10 (v50,v58) (Route.step 16 (v45,v51) (Route.step 22 (v43,v53) (Route.step 29 (v48,v55) (Route.step 35 (v49,v54) (Route.last 41 (v46,v61))))))))
private theorem slab43 {x y : ℝ} (lo : 1119232≤ x) (hi : x≤1146469) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1119232) (r:=1146469) (B:=1966080) r43 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r44 : Route := Route.step 3 (v41,v52) (Route.step 9 (v50,v52) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v51,v53) (Route.step 22 (v43,v53) (Route.step 29 (v48,v55) (Route.step 35 (v49,v54) (Route.last 41 (v46,v61)))))))))
private theorem slab44 {x y : ℝ} (lo : 1146469≤ x) (hi : x≤1157894) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1146469) (r:=1157894) (B:=1966080) r44 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r45 : Route := Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v51,v53) (Route.step 22 (v43,v53) (Route.step 29 (v48,v55) (Route.step 35 (v49,v54) (Route.last 41 (v46,v61))))))))
private theorem slab45 {x y : ℝ} (lo : 1157894≤ x) (hi : x≤1192706) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1157894) (r:=1192706) (B:=1966080) r45 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r46 : Route := Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v53,v63) (Route.step 29 (v48,v55) (Route.step 35 (v49,v54) (Route.last 41 (v46,v61)))))))
private theorem slab46 {x y : ℝ} (lo : 1192706≤ x) (hi : x≤1246304) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1192706) (r:=1246304) (B:=1966080) r46 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r47 : Route := Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v53,v63) (Route.step 29 (v48,v55) (Route.step 35 (v54,v55) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61))))))))
private theorem slab47 {x y : ℝ} (lo : 1246304≤ x) (hi : x≤1275105) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1246304) (r:=1275105) (B:=1966080) r47 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r48 : Route := Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61)))))))
private theorem slab48 {x y : ℝ} (lo : 1275105≤ x) (hi : x≤1276199) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1275105) (r:=1276199) (B:=1966080) r48 (v47,v56) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r49 : Route := Route.step 4 (v56,v59) (Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v51,v57) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61))))))))
private theorem slab49 {x y : ℝ} (lo : 1276199≤ x) (hi : x≤1306909) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1276199) (r:=1306909) (B:=1966080) r49 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r50 : Route := Route.step 4 (v56,v59) (Route.step 3 (v52,v59) (Route.step 10 (v50,v58) (Route.step 16 (v57,v58) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61)))))))))
private theorem slab50 {x y : ℝ} (lo : 1306909≤ x) (hi : x≤1312189) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1306909) (r:=1312189) (B:=1966080) r50 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r51 : Route := Route.step 4 (v56,v59) (Route.step 3 (v52,v59) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61))))))))
private theorem slab51 {x y : ℝ} (lo : 1312189≤ x) (hi : x≤1313419) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1312189) (r:=1313419) (B:=1966080) r51 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r52 : Route := Route.step 4 (v59,v64) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v54,v60) (Route.last 41 (v46,v61)))))))
private theorem slab52 {x y : ℝ} (lo : 1313419≤ x) (hi : x≤1334659) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1313419) (r:=1334659) (B:=1966080) r52 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r53 : Route := Route.step 4 (v59,v64) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v60,v69) (Route.step 42 (v60,v61) (Route.last 41 (v46,v61))))))))
private theorem slab53 {x y : ℝ} (lo : 1334659≤ x) (hi : x≤1344931) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1334659) (r:=1344931) (B:=1966080) r53 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r54 : Route := Route.step 4 (v59,v64) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v55,v62) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75)))))))
private theorem slab54 {x y : ℝ} (lo : 1344931≤ x) (hi : x≤1347298) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1344931) (r:=1347298) (B:=1966080) r54 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r55 : Route := Route.step 4 (v59,v64) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v53,v63) (Route.step 29 (v62,v63) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75))))))))
private theorem slab55 {x y : ℝ} (lo : 1347298≤ x) (hi : x≤1362621) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1347298) (r:=1362621) (B:=1966080) r55 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r56 : Route := Route.step 4 (v59,v64) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v63,v66) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75)))))))
private theorem slab56 {x y : ℝ} (lo : 1362621≤ x) (hi : x≤1408983) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1362621) (r:=1408983) (B:=1966080) r56 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r57 : Route := Route.step 4 (v64,v71) (Route.step 11 (v64,v65) (Route.step 10 (v58,v65) (Route.step 17 (v57,v67) (Route.step 23 (v63,v66) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75))))))))
private theorem slab57 {x y : ℝ} (lo : 1408983≤ x) (hi : x≤1489589) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1408983) (r:=1489589) (B:=1966080) r57 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r58 : Route := Route.step 4 (v64,v71) (Route.step 11 (v65,v68) (Route.step 17 (v57,v67) (Route.step 23 (v63,v66) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75)))))))
private theorem slab58 {x y : ℝ} (lo : 1489589≤ x) (hi : x≤1489991) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1489589) (r:=1489991) (B:=1966080) r58 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r59 : Route := Route.step 4 (v64,v71) (Route.step 11 (v65,v68) (Route.step 17 (v57,v67) (Route.step 23 (v66,v67) (Route.step 24 (v66,v77) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75))))))))
private theorem slab59 {x y : ℝ} (lo : 1489991≤ x) (hi : x≤1538736) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1489991) (r:=1538736) (B:=1966080) r59 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r60 : Route := Route.step 4 (v64,v71) (Route.step 11 (v65,v68) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75)))))))
private theorem slab60 {x y : ℝ} (lo : 1538736≤ x) (hi : x≤1607451) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1538736) (r:=1607451) (B:=1966080) r60 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r61 : Route := Route.step 4 (v64,v71) (Route.step 11 (v68,v79) (Route.step 18 (v68,v73) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v62,v70) (Route.step 36 (v60,v69) (Route.last 42 (v61,v75))))))))
private theorem slab61 {x y : ℝ} (lo : 1607451≤ x) (hi : x≤1611126) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1607451) (r:=1611126) (B:=1966080) r61 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r62 : Route := Route.step 4 (v64,v71) (Route.step 11 (v68,v79) (Route.step 18 (v68,v73) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v62,v70) (Route.step 36 (v69,v70) (Route.step 37 (v69,v74) (Route.last 42 (v61,v75)))))))))
private theorem slab62 {x y : ℝ} (lo : 1611126≤ x) (hi : x≤1612264) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1611126) (r:=1612264) (B:=1966080) r62 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r63 : Route := Route.step 4 (v64,v71) (Route.step 11 (v68,v79) (Route.step 18 (v68,v73) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v69,v74) (Route.last 42 (v61,v75))))))))
private theorem slab63 {x y : ℝ} (lo : 1612264≤ x) (hi : x≤1621140) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1612264) (r:=1621140) (B:=1966080) r63 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r64 : Route := Route.step 4 (v71,v72) (Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v68,v73) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v69,v74) (Route.last 42 (v61,v75)))))))))
private theorem slab64 {x y : ℝ} (lo : 1621140≤ x) (hi : x≤1632968) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1621140) (r:=1632968) (B:=1966080) r64 (v56,v72) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r65 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v68,v73) (Route.step 17 (v67,v73) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v69,v74) (Route.last 42 (v61,v75))))))))
private theorem slab65 {x y : ℝ} (lo : 1632968≤ x) (hi : x≤1645875) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1632968) (r:=1645875) (B:=1966080) r65 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r66 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v73,v78) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v69,v74) (Route.last 42 (v61,v75)))))))
private theorem slab66 {x y : ℝ} (lo : 1645875≤ x) (hi : x≤1661220) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1645875) (r:=1661220) (B:=1966080) r66 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r67 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v73,v78) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v74,v88) (Route.step 43 (v74,v75) (Route.last 42 (v61,v75))))))))
private theorem slab67 {x y : ℝ} (lo : 1661220≤ x) (hi : x≤1680029) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1661220) (r:=1680029) (B:=1966080) r67 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r68 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v73,v78) (Route.step 24 (v66,v77) (Route.step 30 (v70,v76) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89)))))))
private theorem slab68 {x y : ℝ} (lo : 1680029≤ x) (hi : x≤1699844) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1680029) (r:=1699844) (B:=1966080) r68 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r69 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v73,v78) (Route.step 24 (v66,v77) (Route.step 30 (v76,v77) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89))))))))
private theorem slab69 {x y : ℝ} (lo : 1699844≤ x) (hi : x≤1702253) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1699844) (r:=1702253) (B:=1966080) r69 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r70 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v73,v78) (Route.step 24 (v77,v81) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89)))))))
private theorem slab70 {x y : ℝ} (lo : 1702253≤ x) (hi : x≤1712640) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1702253) (r:=1712640) (B:=1966080) r70 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r71 : Route := Route.step 5 (v71,v80) (Route.step 11 (v68,v79) (Route.step 18 (v78,v85) (Route.step 25 (v78,v81) (Route.step 24 (v77,v81) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89))))))))
private theorem slab71 {x y : ℝ} (lo : 1712640≤ x) (hi : x≤1731840) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1712640) (r:=1731840) (B:=1966080) r71 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r72 : Route := Route.step 5 (v71,v80) (Route.step 11 (v79,v80) (Route.step 12 (v79,v84) (Route.step 18 (v78,v85) (Route.step 25 (v78,v81) (Route.step 24 (v77,v81) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89)))))))))
private theorem slab72 {x y : ℝ} (lo : 1731840≤ x) (hi : x≤1755136) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1731840) (r:=1755136) (B:=1966080) r72 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r73 : Route := Route.step 5 (v80,v83) (Route.step 12 (v79,v84) (Route.step 18 (v78,v85) (Route.step 25 (v78,v81) (Route.step 24 (v77,v81) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89))))))))
private theorem slab73 {x y : ℝ} (lo : 1755136≤ x) (hi : x≤1881955) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1755136) (r:=1881955) (B:=1966080) r73 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private def r74 : Route := Route.step 5 (v80,v83) (Route.step 12 (v79,v84) (Route.step 18 (v78,v85) (Route.step 25 (v81,v86) (Route.step 31 (v76,v87) (Route.step 37 (v74,v88) (Route.last 43 (v75,v89)))))))
private theorem slab74 {x y : ℝ} (lo : 1881955≤ x) (hi : x≤1966080) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  exact slab_sound (l:=1881955) (r:=1966080) (B:=1966080) r74 (v72,v82) (by decide +kernel) (by exact_mod_cast lo) (by exact_mod_cast hi) yl (by exact_mod_cast yh)
private theorem cover {x y : ℝ} (xl : 0≤ x) (xh : x≤1966080) (yl : 0≤ y) (yh : y≤1966080) : Covered cells x y := by
  by_cases h37 : x≤985767
  · by_cases h18 : x≤512000
    · by_cases h9 : x≤310164
      · by_cases h4 : x≤225280
        · by_cases h2 : x≤153740
          · by_cases h1 : x≤153498
            · exact slab0 xl h1 yl yh
            · exact slab1 (le_of_lt (lt_of_not_ge h1)) h2 yl yh
          · by_cases h3 : x≤215553
            · exact slab2 (le_of_lt (lt_of_not_ge h2)) h3 yl yh
            · exact slab3 (le_of_lt (lt_of_not_ge h3)) h4 yl yh
        · by_cases h6 : x≤280566
          · by_cases h5 : x≤254445
            · exact slab4 (le_of_lt (lt_of_not_ge h4)) h5 yl yh
            · exact slab5 (le_of_lt (lt_of_not_ge h5)) h6 yl yh
          · by_cases h7 : x≤290753
            · exact slab6 (le_of_lt (lt_of_not_ge h6)) h7 yl yh
            · by_cases h8 : x≤293375
              · exact slab7 (le_of_lt (lt_of_not_ge h7)) h8 yl yh
              · exact slab8 (le_of_lt (lt_of_not_ge h8)) h9 yl yh
      · by_cases h13 : x≤354880
        · by_cases h11 : x≤337840
          · by_cases h10 : x≤326897
            · exact slab9 (le_of_lt (lt_of_not_ge h9)) h10 yl yh
            · exact slab10 (le_of_lt (lt_of_not_ge h10)) h11 yl yh
          · by_cases h12 : x≤343148
            · exact slab11 (le_of_lt (lt_of_not_ge h11)) h12 yl yh
            · exact slab12 (le_of_lt (lt_of_not_ge h12)) h13 yl yh
        · by_cases h15 : x≤486348
          · by_cases h14 : x≤361057
            · exact slab13 (le_of_lt (lt_of_not_ge h13)) h14 yl yh
            · exact slab14 (le_of_lt (lt_of_not_ge h14)) h15 yl yh
          · by_cases h16 : x≤505856
            · exact slab15 (le_of_lt (lt_of_not_ge h15)) h16 yl yh
            · by_cases h17 : x≤509281
              · exact slab16 (le_of_lt (lt_of_not_ge h16)) h17 yl yh
              · exact slab17 (le_of_lt (lt_of_not_ge h17)) h18 yl yh
    · by_cases h27 : x≤671304
      · by_cases h22 : x≤620329
        · by_cases h20 : x≤609324
          · by_cases h19 : x≤596331
            · exact slab18 (le_of_lt (lt_of_not_ge h18)) h19 yl yh
            · exact slab19 (le_of_lt (lt_of_not_ge h19)) h20 yl yh
          · by_cases h21 : x≤618656
            · exact slab20 (le_of_lt (lt_of_not_ge h20)) h21 yl yh
            · exact slab21 (le_of_lt (lt_of_not_ge h21)) h22 yl yh
        · by_cases h24 : x≤640023
          · by_cases h23 : x≤639407
            · exact slab22 (le_of_lt (lt_of_not_ge h22)) h23 yl yh
            · exact slab23 (le_of_lt (lt_of_not_ge h23)) h24 yl yh
          · by_cases h25 : x≤647392
            · exact slab24 (le_of_lt (lt_of_not_ge h24)) h25 yl yh
            · by_cases h26 : x≤668510
              · exact slab25 (le_of_lt (lt_of_not_ge h25)) h26 yl yh
              · exact slab26 (le_of_lt (lt_of_not_ge h26)) h27 yl yh
      · by_cases h32 : x≤857626
        · by_cases h29 : x≤801819
          · by_cases h28 : x≤729180
            · exact slab27 (le_of_lt (lt_of_not_ge h27)) h28 yl yh
            · exact slab28 (le_of_lt (lt_of_not_ge h28)) h29 yl yh
          · by_cases h30 : x≤822480
            · exact slab29 (le_of_lt (lt_of_not_ge h29)) h30 yl yh
            · by_cases h31 : x≤822618
              · exact slab30 (le_of_lt (lt_of_not_ge h30)) h31 yl yh
              · exact slab31 (le_of_lt (lt_of_not_ge h31)) h32 yl yh
        · by_cases h34 : x≤948264
          · by_cases h33 : x≤897035
            · exact slab32 (le_of_lt (lt_of_not_ge h32)) h33 yl yh
            · exact slab33 (le_of_lt (lt_of_not_ge h33)) h34 yl yh
          · by_cases h35 : x≤970631
            · exact slab34 (le_of_lt (lt_of_not_ge h34)) h35 yl yh
            · by_cases h36 : x≤983624
              · exact slab35 (le_of_lt (lt_of_not_ge h35)) h36 yl yh
              · exact slab36 (le_of_lt (lt_of_not_ge h36)) h37 yl yh
  · by_cases h56 : x≤1362621
    · by_cases h46 : x≤1192706
      · by_cases h41 : x≤996660
        · by_cases h39 : x≤989288
          · by_cases h38 : x≤988781
            · exact slab37 (le_of_lt (lt_of_not_ge h37)) h38 yl yh
            · exact slab38 (le_of_lt (lt_of_not_ge h38)) h39 yl yh
          · by_cases h40 : x≤993871
            · exact slab39 (le_of_lt (lt_of_not_ge h39)) h40 yl yh
            · exact slab40 (le_of_lt (lt_of_not_ge h40)) h41 yl yh
        · by_cases h43 : x≤1119232
          · by_cases h42 : x≤1011514
            · exact slab41 (le_of_lt (lt_of_not_ge h41)) h42 yl yh
            · exact slab42 (le_of_lt (lt_of_not_ge h42)) h43 yl yh
          · by_cases h44 : x≤1146469
            · exact slab43 (le_of_lt (lt_of_not_ge h43)) h44 yl yh
            · by_cases h45 : x≤1157894
              · exact slab44 (le_of_lt (lt_of_not_ge h44)) h45 yl yh
              · exact slab45 (le_of_lt (lt_of_not_ge h45)) h46 yl yh
      · by_cases h51 : x≤1312189
        · by_cases h48 : x≤1275105
          · by_cases h47 : x≤1246304
            · exact slab46 (le_of_lt (lt_of_not_ge h46)) h47 yl yh
            · exact slab47 (le_of_lt (lt_of_not_ge h47)) h48 yl yh
          · by_cases h49 : x≤1276199
            · exact slab48 (le_of_lt (lt_of_not_ge h48)) h49 yl yh
            · by_cases h50 : x≤1306909
              · exact slab49 (le_of_lt (lt_of_not_ge h49)) h50 yl yh
              · exact slab50 (le_of_lt (lt_of_not_ge h50)) h51 yl yh
        · by_cases h53 : x≤1334659
          · by_cases h52 : x≤1313419
            · exact slab51 (le_of_lt (lt_of_not_ge h51)) h52 yl yh
            · exact slab52 (le_of_lt (lt_of_not_ge h52)) h53 yl yh
          · by_cases h54 : x≤1344931
            · exact slab53 (le_of_lt (lt_of_not_ge h53)) h54 yl yh
            · by_cases h55 : x≤1347298
              · exact slab54 (le_of_lt (lt_of_not_ge h54)) h55 yl yh
              · exact slab55 (le_of_lt (lt_of_not_ge h55)) h56 yl yh
    · by_cases h65 : x≤1632968
      · by_cases h60 : x≤1538736
        · by_cases h58 : x≤1489589
          · by_cases h57 : x≤1408983
            · exact slab56 (le_of_lt (lt_of_not_ge h56)) h57 yl yh
            · exact slab57 (le_of_lt (lt_of_not_ge h57)) h58 yl yh
          · by_cases h59 : x≤1489991
            · exact slab58 (le_of_lt (lt_of_not_ge h58)) h59 yl yh
            · exact slab59 (le_of_lt (lt_of_not_ge h59)) h60 yl yh
        · by_cases h62 : x≤1611126
          · by_cases h61 : x≤1607451
            · exact slab60 (le_of_lt (lt_of_not_ge h60)) h61 yl yh
            · exact slab61 (le_of_lt (lt_of_not_ge h61)) h62 yl yh
          · by_cases h63 : x≤1612264
            · exact slab62 (le_of_lt (lt_of_not_ge h62)) h63 yl yh
            · by_cases h64 : x≤1621140
              · exact slab63 (le_of_lt (lt_of_not_ge h63)) h64 yl yh
              · exact slab64 (le_of_lt (lt_of_not_ge h64)) h65 yl yh
      · by_cases h70 : x≤1702253
        · by_cases h67 : x≤1661220
          · by_cases h66 : x≤1645875
            · exact slab65 (le_of_lt (lt_of_not_ge h65)) h66 yl yh
            · exact slab66 (le_of_lt (lt_of_not_ge h66)) h67 yl yh
          · by_cases h68 : x≤1680029
            · exact slab67 (le_of_lt (lt_of_not_ge h67)) h68 yl yh
            · by_cases h69 : x≤1699844
              · exact slab68 (le_of_lt (lt_of_not_ge h68)) h69 yl yh
              · exact slab69 (le_of_lt (lt_of_not_ge h69)) h70 yl yh
        · by_cases h72 : x≤1731840
          · by_cases h71 : x≤1712640
            · exact slab70 (le_of_lt (lt_of_not_ge h70)) h71 yl yh
            · exact slab71 (le_of_lt (lt_of_not_ge h71)) h72 yl yh
          · by_cases h73 : x≤1755136
            · exact slab72 (le_of_lt (lt_of_not_ge h72)) h73 yl yh
            · by_cases h74 : x≤1881955
              · exact slab73 (le_of_lt (lt_of_not_ge h73)) h74 yl yh
              · exact slab74 (le_of_lt (lt_of_not_ge h74)) xh yl yh
private def scaled (p : Fin 7681 × Fin 7681) : Point := (256*(p.1.val:ℝ),256*(p.2.val:ℝ))
def regions (i : Fin 44) : Set (Fin 7681 × Fin 7681) := {p | Inside cells[i.val] (scaled p)}
theorem covers_mesh (p : Fin 7681 × Fin 7681) : ∃ i : Fin 44, p∈regions i := by
  have xl := p.1.isLt
  have yl := p.2.isLt
  have xh : (p.1.val:ℝ)≤7680 := by exact_mod_cast (show p.1.val≤7680 by omega)
  have yh : (p.2.val:ℝ)≤7680 := by exact_mod_cast (show p.2.val≤7680 by omega)
  obtain ⟨i,inside⟩ := cover (x:=256*(p.1.val:ℝ)) (y:=256*(p.2.val:ℝ)) (by positivity) (by linarith) (by positivity) (by linarith)
  exact ⟨i,inside⟩
theorem small_mesh (i : Fin 44) (p q : Fin 7681 × Fin 7681) (hp : p∈regions i) (hq : q∈regions i) :
    (|(p.1.val:ℤ)-q.1.val|+1)^2+(|(p.2.val:ℤ)-q.2.val|+1)^2≤1536^2 := by
  have bound := safe_rounded (inside_safe (by decide) (all_safe i) hp hq)
  change (|256*(p.1.val:ℝ)-256*q.1.val|+256)^2+(|256*(p.2.val:ℝ)-256*q.2.val|+256)^2≤ (393216:ℝ)^2 at bound
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul] at bound
  norm_num at bound
  have h : (|(p.1.val:ℝ)-q.1.val|+1)^2+(|(p.2.val:ℝ)-q.2.val|+1)^2≤1536^2 := by nlinarith only [bound]
  exact_mod_cast h

private def scaleReal (p : Point) : Point := (1966080*p.1,1966080*p.2)
def planeRegion (i : Fin 44) : Set Point := {p | Inside cells[i.val] (scaleReal p)}
theorem cover_real (p : Point) (hx : 0≤ p.1 ∧ p.1≤1) (hy : 0≤ p.2 ∧ p.2≤1) :
    ∃ i, p∈planeRegion i := by
  obtain ⟨i,h⟩ := cover (x:=1966080*p.1) (y:=1966080*p.2)
    (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith [hy.2])
  exact ⟨i,h⟩
theorem region_segment (i : Fin 44) (p q : Point) (hp : p∈planeRegion i) (hq : q∈planeRegion i)
    (t : ℝ) (lo : 0≤ t) (hi : t≤1) : mix t p q ∈ planeRegion i := by
  change Inside cells[i.val] (scaleReal (mix t p q))
  have e : scaleReal (mix t p q)=mix t (scaleReal p) (scaleReal q) := by
    apply Prod.ext <;> dsimp [scaleReal,mix] <;> ring
  rw [e]
  exact Inside.segment hp hq t lo hi
theorem region_diameter (i : Fin 44) (p q : Point) (hp : p∈planeRegion i) (hq : q∈planeRegion i) :
    (7680*|p.1-q.1|+1)^2+(7680*|p.2-q.2|+1)^2≤ (1536:ℝ)^2 := by
  have bound := safe_rounded (inside_safe (by decide) (all_safe i) hp hq)
  change (|1966080*p.1-1966080*q.1|+256)^2+(|1966080*p.2-1966080*q.2|+256)^2≤ (393216:ℝ)^2 at bound
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul] at bound
  norm_num at bound
  nlinarith only [bound]
end CirclePackingPolygonData

theorem solution :
    ∃ C : Fin 44 → Set CirclePackingConstants.Point,
      (∀ p : CirclePackingConstants.Point, 0≤ p.1 → p.1≤1 → 0≤ p.2 → p.2≤1 → ∃ i, p∈C i) ∧
      (∀ i (p q : CirclePackingConstants.Point), p∈C i → q∈C i → ∀ t : ℝ, 0≤ t → t≤1 →
        ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)∈C i) ∧
      (∀ i (p q : CirclePackingConstants.Point), p∈C i → q∈C i →
        (7680*|p.1-q.1|+1)^2+(7680*|p.2-q.2|+1)^2≤ (1536:ℝ)^2) ∧
      ∀ q : Fin 36 → CirclePackingConstants.Point,
        (∀ i, 0≤ (q i).1 ∧ (q i).1≤1 ∧ 0≤ (q i).2 ∧ (q i).2≤1) →
        (∀ i j, i≠j → 1/25 < CirclePackingConstants.sqDist (q i) (q j)) →
        ∃ f : Fin 36 ↪ Fin 44, ∀ i, q i ∈ C (f i) := by
  classical
  refine ⟨CirclePackingPolygonData.planeRegion,
    fun p a b c d => CirclePackingPolygonData.cover_real p ⟨a,b⟩ ⟨c,d⟩,
    fun i p q hp hq t lo hi => CirclePackingPolygonData.region_segment i p q hp hq t lo hi,
    CirclePackingPolygonData.region_diameter,?_⟩
  intro q box sep
  choose f hf using fun i => CirclePackingPolygonData.cover_real (q i) ⟨(box i).1,(box i).2.1⟩ (box i).2.2
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have hq : q j∈CirclePackingPolygonData.planeRegion (f i) := eq ▸ hf j
    have bound := CirclePackingPolygonData.region_diameter _ _ _ (hf i) hq
    have far := sep i j ne
    unfold CirclePackingConstants.sqDist at far
    have xx := sq_abs ((q i).1-(q j).1)
    have yy := sq_abs ((q i).2-(q j).2)
    nlinarith only [bound,far,xx,yy,abs_nonneg ((q i).1-(q j).1),abs_nonneg ((q i).2-(q j).2)]
  exact ⟨⟨f,inj⟩,hf⟩
