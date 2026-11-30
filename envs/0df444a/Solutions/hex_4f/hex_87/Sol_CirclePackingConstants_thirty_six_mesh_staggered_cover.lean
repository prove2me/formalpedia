-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_mesh_staggered_cover
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:48:54.168425+00:00
-- url     : https://prove2.me/submissions/df4a4c50-9fae-4837-9796-b10aa9f8f0f7

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingFortyFive

def sites : Finset (Fin 7 × Fin 13) := Finset.univ.filter fun a => (a.1.val+a.2.val)%2=1
abbrev Site := {a // a ∈ sites}

theorem card_sites : sites.card=45 := by decide

def center (a : Site) : ℤ × ℤ := (640*(a.val.2.val:ℤ),384+1152*(a.val.1.val:ℤ))
def squared (p c : ℤ × ℤ) := (p.1-c.1)^2+(p.2-c.2)^2

private theorem below_chord {x y : ℤ} (hx : 0 ≤ x) (hX : x ≤ 640) (hy : 0 ≤ y)
    (line : 160*y ≤ 120640-89*x) : x^2+y^2 ≤ 754^2 := by
  have first := mul_nonneg (show 0 ≤ 120640-89*x-160*y by omega)
      (show 0 ≤ 120640-89*x+160*y by omega)
  have cap := mul_nonneg hx (show 0 ≤ 640-x by omega)
  nlinarith only [first,cap,hx]

private theorem covered_strip {x y : ℤ} (hx : 0 ≤ x) (hX : x ≤ 640)
    (hy : 0 ≤ y) (hY : y ≤ 1152) :
    x^2+y^2 ≤ 754^2 ∨ (640-x)^2+(1152-y)^2 ≤ 754^2 := by
  by_cases h : 160*y ≤ 120640-89*x
  · exact Or.inl (below_chord hx hX hy h)
  · exact Or.inr (below_chord (by omega) (by omega) (by omega) (by omega))

private theorem as_site {r j : ℤ} (hr : 0 ≤ r) (hR : r ≤ 6) (hj : 0 ≤ j) (hJ : j ≤ 12)
    (parity : (r+j)%2=1) :
    ∃ a : Site, center a = (640*j,384+1152*r) := by
  let rr : Fin 7 := ⟨r.toNat,by omega⟩
  let jj : Fin 13 := ⟨j.toNat,by omega⟩
  have mem : (rr,jj) ∈ sites := by
    simp only [sites,Finset.mem_filter,Finset.mem_univ,true_and]
    change (r.toNat+j.toNat)%2=1
    omega
  refine ⟨⟨(rr,jj),mem⟩,?_⟩
  simp [center,rr,jj,Int.toNat_of_nonneg hr,Int.toNat_of_nonneg hj]

private theorem end_row {r x y : ℤ} (row : r=0 ∨ r=6) (hx : 0 ≤ x) (hX : x ≤ 7680)
    (hy : -384 ≤ y-(384+1152*r)) (hY : y-(384+1152*r) ≤ 384) :
    ∃ a : Site, squared (x,y) (center a) ≤ 754^2 := by
  let k := min 5 (x/1280)
  have fact : 0 ≤ k ∧ k ≤ 5 ∧ -640 ≤ x-640*(2*k+1) ∧ x-640*(2*k+1) ≤ 640 := by
    dsimp [k]; omega
  obtain ⟨a,ha⟩ := as_site (r:=r) (j:=2*k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨a,?_⟩
  rw [ha]
  change (x-640*(2*k+1))^2+(y-(384+1152*r))^2 ≤ _
  have xx := mul_nonneg (show 0 ≤ 640-(x-640*(2*k+1)) by omega) (show 0 ≤ 640+(x-640*(2*k+1)) by omega)
  have yy := mul_nonneg (show 0 ≤ 384-(y-(384+1152*r)) by omega) (show 0 ≤ 384+(y-(384+1152*r)) by omega)
  nlinarith only [xx,yy]

theorem cover (p : ℤ × ℤ) (box : 0 ≤ p.1 ∧ p.1 ≤ 7680 ∧ 0 ≤ p.2 ∧ p.2 ≤ 7680) :
    ∃ a : Site, squared p (center a) ≤ 754^2 := by
  rcases p with ⟨x,y⟩
  change 0 ≤ x ∧ x ≤ 7680 ∧ 0 ≤ y ∧ y ≤ 7680 at box
  by_cases bot : y ≤ 384
  · exact end_row (r:=0) (Or.inl rfl) box.1 box.2.1 (by omega) (by omega)
  by_cases top : 7296 ≤ y
  · exact end_row (r:=6) (Or.inr rfl) box.1 box.2.1 (by omega) (by omega)
  let r := (y-384)/1152
  let j := min 11 (x/640)
  let u := x-640*j
  let v := y-(384+1152*r)
  have ranges : 0 ≤ r ∧ r ≤ 5 ∧ 0 ≤ j ∧ j ≤ 11 ∧ 0 ≤ u ∧ u ≤ 640 ∧ 0 ≤ v ∧ v ≤ 1152 := by
    dsimp [r,j,u,v]; omega
  have emit (a b : ℤ) (hr : 0 ≤ a) (hR : a ≤ 6) (hc : 0 ≤ b) (hC : b ≤ 12)
      (parity : (a+b)%2=1) (dist : (x-640*b)^2+(y-(384+1152*a))^2 ≤ 754^2) :
      ∃ t : Site, squared (x,y) (center t) ≤ 754^2 := by
    obtain ⟨t,ht⟩ := as_site hr hR hc hC parity
    exact ⟨t,by simpa [ht,squared] using dist⟩
  by_cases odd : (r+j)%2=1
  · rcases covered_strip (x:=u) (y:=v) (by omega) (by omega) (by omega) (by omega) with near | far
    · exact emit r j (by omega) (by omega) (by omega) (by omega) odd near
    · apply emit (r+1) (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp [u,v] at far
      nlinarith only [far]
  · rcases covered_strip (x:=640-u) (y:=v) (by omega) (by omega) (by omega) (by omega) with near | far
    · apply emit r (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp [u,v] at near
      nlinarith only [near]
    · apply emit (r+1) j (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp [u,v] at far
      nlinarith only [far]

theorem nearest (p : ℤ × ℤ) (box : 0 ≤ p.1 ∧ p.1 ≤ 7680 ∧ 0 ≤ p.2 ∧ p.2 ≤ 7680) :
    ∃ a : Site, squared p (center a) ≤ 754^2 ∧ ∀ t : Site, squared p (center a) ≤ squared p (center t) := by
  classical
  obtain ⟨a,good⟩ := cover p box
  obtain ⟨b,_,best⟩ := Finset.exists_min_image (Finset.univ : Finset Site) (fun t => squared p (center t)) ⟨a,Finset.mem_univ _⟩
  exact ⟨b,(best a (Finset.mem_univ _)).trans good,fun t => best t (Finset.mem_univ _)⟩

theorem injective_sites {n : ℕ} (p : Fin n → ℤ × ℤ)
    (box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 7680 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 7680)
    (hd : ∀ i j, i ≠ j → (1536:ℤ)^2 < (|(p i).1-(p j).1|+1)^2+(|(p i).2-(p j).2|+1)^2) :
    ∃ f : Fin n → Site, Function.Injective f ∧ ∀ i, squared (p i) (center (f i)) ≤ 754^2 ∧
      ∀ t : Site, squared (p i) (center (f i)) ≤ squared (p i) (center t) := by
  classical
  choose f hf hbest using fun i => nearest (p i) (box i)
  refine ⟨f,?_,fun i => ⟨hf i,hbest i⟩⟩
  intro i j eq
  by_contra ne
  have hi := hf i
  have hj := hf j
  rw [eq] at hi
  let c := center (f j)
  change ((p i).1-c.1)^2+((p i).2-c.2)^2 ≤ 754^2 at hi
  change ((p j).1-c.1)^2+((p j).2-c.2)^2 ≤ 754^2 at hj
  have xx : |(p i).1-(p j).1| ≤ 7680 := abs_le.mpr ⟨by linarith [(box i).1,(box j).2.1],by linarith [(box i).2.1,(box j).1]⟩
  have yy : |(p i).2-(p j).2| ≤ 7680 := abs_le.mpr ⟨by linarith [(box i).2.2.1,(box j).2.2.2],by linarith [(box i).2.2.2,(box j).2.2.1]⟩
  have apart := hd i j ne
  nlinarith only [apart,hi,hj,xx,yy,sq_abs ((p i).1-(p j).1),sq_abs ((p i).2-(p j).2),
    sq_nonneg ((p i).1+(p j).1-2*c.1),sq_nonneg ((p i).2+(p j).2-2*c.2)]

end CirclePackingFortyFive

theorem solution (q : Fin 36 → Fin 7681 × Fin 7681)
    (hs : ∀ i j, i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1.val-((q j).1.val:ℤ)|+1)^2+
        (|(q i).2.val-((q j).2.val:ℤ)|+1)^2) :
    let d (i : Fin 36) (a : Fin 7 × Fin 13) : ℤ :=
      ((q i).1.val-640*(a.2.val:ℤ))^2+((q i).2.val-(384+1152*(a.1.val:ℤ)))^2
    (Finset.univ.filter (fun a : Fin 7 × Fin 13 => (a.1.val+a.2.val)%2=1)).card=45 ∧
    ∃ f : Fin 36 → Fin 7 × Fin 13, Function.Injective f ∧
      ∀ i, ((f i).1.val+(f i).2.val)%2=1 ∧ d i (f i) ≤ 754^2 ∧
        ∀ a : Fin 7 × Fin 13, (a.1.val+a.2.val)%2=1 → d i (f i) ≤ d i a := by
  classical
  let p (i : Fin 36) : ℤ × ℤ := ((q i).1.val,(q i).2.val)
  have box (i : Fin 36) : 0 ≤ (p i).1 ∧ (p i).1 ≤ 7680 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 7680 := by
    have h1 := (q i).1.isLt
    have h2 := (q i).2.isLt
    dsimp [p]; omega
  obtain ⟨f,inj,h⟩ := CirclePackingFortyFive.injective_sites p box hs
  refine ⟨CirclePackingFortyFive.card_sites,fun i => (f i).val,fun _ _ eq => inj (Subtype.ext eq),?_⟩
  intro i
  refine ⟨(Finset.mem_filter.mp (f i).property).2,(h i).1,?_⟩
  intro a ha
  exact (h i).2 ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
