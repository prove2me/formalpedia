-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_23_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:00:14.398203+00:00
-- url     : https://prove2.me/submissions/735cc283-6efb-40c8-84c5-c45cc7a5a653

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_23_b`

Title: Degree-7 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.23, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry17323bAux

open RNotes RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (ep epD epN Realizes realizes_X realizes_mul realizes_pow realizes_epD eta_pow_q qnome qnome_lt)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f nome K)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open UpperHalfPlane Filter Set
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

/-! Level 28, weight 16.  The exponent rows (ordered 1,2,4,7,14,28)
are chosen by clearing the five terms with a common positive eta product.
Their initial q-powers are 14,11,14,11,12. -/

private def aa : Fin 5 → ℕ := ![4,0,4,8,4]
private def bb : Fin 5 → ℕ := ![4,12,12,0,8]
private def cc : Fin 5 → ℕ := ![4,4,0,8,4]
private def dd : Fin 5 → ℕ := ![4,8,4,0,4]
private def ee : Fin 5 → ℕ := ![12,4,4,16,8]
private def ff : Fin 5 → ℕ := ![4,4,8,0,4]
private def ss : Fin 5 → ℕ := ![14,11,14,11,12]

private def cutoff : ℕ := 64
private def count (d : ℕ) : ℕ := cutoff/d+1

def rowPS (R : Type*) [CommRing R] (i : Fin 5) : PowerSeries R :=
  PowerSeries.X^(ss i) *
    (epD R 1 (by decide))^(aa i) *
    (epD R 2 (by decide))^(bb i) *
    (epD R 4 (by decide))^(cc i) *
    (epD R 7 (by decide))^(dd i) *
    (epD R 14 (by decide))^(ee i) *
    (epD R 28 (by decide))^(ff i)

def rowFinitePS (i : Fin 5) : PowerSeries ℤ :=
  PowerSeries.X^(ss i) *
    (epN ℤ 1 (count 1))^(aa i) *
    (epN ℤ 2 (count 2))^(bb i) *
    (epN ℤ 4 (count 4))^(cc i) *
    (epN ℤ 7 (count 7))^(dd i) *
    (epN ℤ 14 (count 14))^(ee i) *
    (epN ℤ 28 (count 28))^(ff i)

def Agrees {R : Type*} [CommRing R] (p q : PowerSeries R) : Prop :=
  ∀ n ≤ cutoff, p.coeff n = q.coeff n

theorem agrees_refl {R : Type*} [CommRing R] (p : PowerSeries R) : Agrees p p :=
  fun _ _ => rfl

theorem agrees_mul {R : Type*} [CommRing R] {p p' q q' : PowerSeries R}
    (hp : Agrees p p') (hq : Agrees q q') : Agrees (p*q) (p'*q') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [hp _ (by omega),hq _ (by omega)]

theorem agrees_pow {R : Type*} [CommRing R] {p q : PowerSeries R}
    (hp : Agrees p q) (a : ℕ) : Agrees (p^a) (q^a) := by
  induction a with
  | zero => simpa only [pow_zero] using agrees_refl (1 : PowerSeries R)
  | succ a ih => simpa only [pow_succ] using agrees_mul ih hp

private theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
    epN R d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-PowerSeries.X^(k+1))) := by
  simp [epN,map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]

theorem epD_agrees (d : ℕ) (hd : d ≠ 0) :
    Agrees (epD ℤ d hd) (epN ℤ d (count d)) := by
  intro n hn
  rw [epN_eq_expand ℤ d (count d) hd,epD,
    PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs with h
  · unfold ep
    apply RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    unfold count
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn)
  · rfl

theorem row_agrees (i : Fin 5) : Agrees (rowPS ℤ i) (rowFinitePS i) := by
  unfold rowPS rowFinitePS
  exact (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 7 (by decide)) _)) (agrees_pow (epD_agrees 14 (by decide)) _)) (agrees_pow (epD_agrees 28 (by decide)) _))

def seed (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed_rep (m : ℕ) : Rep (seed m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0 : ℤ) ++ a)[n]? =
        some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact ha (n-d) ((Nat.sub_le n d).trans hn)
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]
  · have hlt := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0 : ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]

def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step_rep _ _ d ih

def block (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block d r N v)

theorem block_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block,epN] using h
  | succ N ih =>
    simpa only [block,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

def rowVec (i : Fin 5) : List ℤ :=
  (block 28 (ff i) (count 28) (block 14 (ee i) (count 14) (block 7 (dd i) (count 7) (block 4 (cc i) (count 4) (block 2 (bb i) (count 2) (block 1 (aa i) (count 1) (seed (ss i))))))))

theorem rowVec_rep (i : Fin 5) : Rep (rowVec i) (rowPS ℤ i) := by
  have h : Rep (rowVec i) (rowFinitePS i) := by
    unfold rowVec rowFinitePS
    exact (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (seed_rep _)))))))
  intro n hn
  rw [h n hn,row_agrees i n hn]

theorem row_map (i : Fin 5) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i) = rowPS ℂ i := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

def av (v w : List ℤ) : List ℤ := List.zipWith (·+·) v w
def dv (v w : List ℤ) : List ℤ := List.zipWith (·-·) v w
def sv (c : ℕ) (v : List ℤ) : List ℤ := v.map fun a => (c:ℤ)*a

theorem av_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (av v w) (p+q) := by
  intro n hn
  rw [av,List.getElem?_zipWith,hv n hn,hw n hn,map_add] <;> rfl

theorem dv_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (dv v w) (p-q) := by
  intro n hn
  rw [dv,List.getElem?_zipWith,hv n hn,hw n hn,map_sub] <;> rfl

theorem sv_rep (c : ℕ) {v : List ℤ} {p : PowerSeries ℤ}
    (hv : Rep v p) : Rep (sv c v) ((c:PowerSeries ℤ)*p) := by
  intro n hn
  have he : PowerSeries.C (c:ℤ) = (c:PowerSeries ℤ) := by simp only [map_natCast]
  rw [sv,List.getElem?_map,hv n hn,← he,PowerSeries.coeff_C_mul] <;> rfl

private def residual (R : Type*) [CommRing R] : PowerSeries R :=
  rowPS R 1 + rowPS R 2 - rowPS R 3 - 8 * rowPS R 4 - 49 * rowPS R 0

private def vv0 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-4,-2,24,-15,-28,30,-92,112,220,-284,20,-223,-264,952,-72,-161,-388,-650,2004,-417,-368,-2076,-4924,7017,4108,1588,2420,-15124,1112,4680,-924,2780,-26876,12236,27048,22831,40112,-71766,-55904,-2331,-15360,78656,-22292,-22062,67536,61536,184940,-138909,-267168,-149358]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv0_eq : rowVec 0 = vv0 := by
  decide +kernel

private def vv1 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,1,0,-12,0,50,0,-40,-8,-313,96,868,-400,94,320,-3064,2504,2303,-6944,4664,-752,-3862,24672,-8944,-20344,7568,-29312,16284,24496,-40372,21472,29928,78336,58283,-115232,-99672,-170960,3580,173408,-140504,95176,209558,327296,592864,-302832,-703846,-873216,-484104,581552,-297467,207680,765252,880544,2938464,238368]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv1_eq : rowVec 1 = vv1 := by
  decide +kernel

private def vv2 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-4,-10,56,25,-316,70,836,-400,-580,-76,-2284,3609,5592,-6472,-2856,-4161,-964,22318,-6828,-11881,-752,-11372,57220,-21287,-72084,22628,-45612,136428,103448,-177336,31620,-103684,33668,146524,-360472,97223,60720,281282,744512,-618411,-331904,-312512,-670484,763106,-330896,-35872,926860,619491,2009952,-708230]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv2_eq : rowVec 2 = vv2 := by
  decide +kernel

private def vv3 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,1,-8,20,0,-78,128,-104,0,455,-832,260,0,-290,2560,-1880,128,-3713,-2080,10168,-2048,8554,-9984,-21200,13312,1040,29696,-4292,-40960,4428,-14144,89544,33280,-132437,-41808,-108888,159744,285692,-28288,-76440,-475136,48662,310784,91104,215552,-820198,-183040,796120,840960,616197,-1303744,-1842204,-665600,755040,3051264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv3_eq : rowVec 3 = vv3 := by
  decide +kernel

private def vv4 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,1,-4,-6,40,-5,-132,94,36,-59,744,-786,-1372,1450,-556,2114,3068,-7248,-604,628,704,11103,-11596,-3138,2976,3918,39884,-37458,-39772,-2446,-27976,115320,29960,-60010,10764,-71326,133560,-31418,-218736,-56398,-217984,476791,498196,-127822,67136,-607104,-107300,198092,-569228,-192464,-690968,1121522,2160576,474677]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv4_eq : rowVec 4 = vv4 := by
  decide +kernel

private def residualVec : List ℤ :=
  dv (dv (dv (av (rowVec 1) (rowVec 2)) (rowVec 3))
    (sv 8 (rowVec 4))) (sv 49 (rowVec 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_zero :
    residualVec = List.replicate (cutoff+1) 0 := by
  unfold residualVec
  rw [vv1_eq,vv2_eq,vv3_eq,vv4_eq,vv0_eq]
  decide +kernel

private theorem coeff_int (n : ℕ) (hn : n ≤ cutoff) :
    (residual ℤ).coeff n = 0 := by
  have h : Rep residualVec (residual ℤ) := by
    simpa only [residualVec,residual,Nat.cast_ofNat] using
      dv_rep (dv_rep (dv_rep (av_rep (rowVec_rep 1) (rowVec_rep 2))
        (rowVec_rep 3)) (sv_rep 8 (rowVec_rep 4))) (sv_rep 49 (rowVec_rep 0))
  rw [finite_zero] at h
  have he := h n hn
  rw [List.getElem?_replicate_of_lt (Nat.lt_succ_of_le hn)] at he
  exact (Option.some.inj he).symm

private theorem coeff_complex (n : ℕ) (hn : n ≤ cutoff) :
    (residual ℂ).coeff n = 0 := by
  have he : PowerSeries.map (Int.castRingHom ℂ) (residual ℤ) = residual ℂ := by
    simp [residual,row_map,map_ofNat]
  rw [← he,PowerSeries.coeff_map,coeff_int n hn]
  exact map_zero _

private abbrev MF := ModularForm (Gamma0Real 28) 16

private def er (i : Fin 5) (d : ℕ) : ℤ :=
  if d=1 then (aa i:ℤ) else
  if d=2 then (bb i:ℤ) else
  if d=4 then (cc i:ℤ) else
  if d=7 then (dd i:ℤ) else
  if d=14 then (ee i:ℤ) else
  if d=28 then (ff i:ℤ) else 0

private theorem divs28 : (28:ℕ).divisors = {1,2,4,7,14,28} := by
  first
  | decide +kernel
  | ext d
    by_cases hd : d ≤ 28
    · interval_cases d <;> norm_num [Nat.mem_divisors]
    · have hn : d ∉ (28:ℕ).divisors := fun h => hd (Nat.divisor_le h)
      simp only [hn,Finset.mem_insert,Finset.mem_singleton,false_iff]
      omega

private theorem criterion (i : Fin 5) : EtaQuotientCriterion 28 (er i) 16 := by
  refine ⟨by decide,by decide,?_,⟨8,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,divs28]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,divs28]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,divs28]
    fin_cases i <;> decide +kernel
  · refine ⟨(2:ℚ)^(bb i/2)*4^(cc i/2)*7^(dd i/2)*14^(ee i/2)*28^(ff i/2),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,divs28,er,aa,bb,cc,dd,ee,ff,
      Finset.prod_insert,_root_.zpow_natCast] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    split_ifs <;> positivity

private def form (i : Fin 5) : MF :=
  (etaQuotientModularCriterion 28 (er i) 16 (criterion i)).choose

private theorem form_eq (i : Fin 5) (τ : ℍ) :
    form i τ = etaQuotient 28 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 28 (er i) 16 (criterion i)).choose_spec τ

private theorem form_eta (i : Fin 5) (τ : ℍ) :
    form i τ =
      ModularForm.eta (τ:ℂ)^(aa i) *
      ModularForm.eta (2*(τ:ℂ))^(bb i) *
      ModularForm.eta (4*(τ:ℂ))^(cc i) *
      ModularForm.eta (7*(τ:ℂ))^(dd i) *
      ModularForm.eta (14*(τ:ℂ))^(ee i) *
      ModularForm.eta (28*(τ:ℂ))^(ff i) := by
  rw [form_eq,etaQuotient,divs28]
  norm_num [er,Finset.prod_insert,_root_.zpow_natCast] <;> ring

private def rowDisk (i : Fin 5) (q : ℂ) : ℂ :=
  q^(ss i) *
    eulerDisk643 (q^1)^(aa i) *
    eulerDisk643 (q^2)^(bb i) *
    eulerDisk643 (q^4)^(cc i) *
    eulerDisk643 (q^7)^(dd i) *
    eulerDisk643 (q^14)^(ee i) *
    eulerDisk643 (q^28)^(ff i)

private theorem realizes_row (i : Fin 5) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ i) (rowDisk i q) := by
  unfold rowPS rowDisk
  exact (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q (ss i)) (realizes_pow (realizes_epD q hq 1 (by decide)) (aa i))) (realizes_pow (realizes_epD q hq 2 (by decide)) (bb i))) (realizes_pow (realizes_epD q hq 4 (by decide)) (cc i))) (realizes_pow (realizes_epD q hq 7 (by decide)) (dd i))) (realizes_pow (realizes_epD q hq 14 (by decide)) (ee i))) (realizes_pow (realizes_epD q hq 28 (by decide)) (ff i)))

private theorem row_exponent (i : Fin 5) :
    aa i+2*bb i+4*cc i+7*dd i+14*ee i+28*ff i=24*ss i := by
  fin_cases i <;> decide

private theorem form_apply (i : Fin 5) (τ : ℍ) :
    form i τ = rowDisk i (qnome τ) := by
  have h1 := eta_pow_q 1 (aa i) τ
  have h2 := eta_pow_q 2 (bb i) τ
  have h4 := eta_pow_q 4 (cc i) τ
  have h7 := eta_pow_q 7 (dd i) τ
  have h14 := eta_pow_q 14 (ee i) τ
  have h28 := eta_pow_q 28 (ff i) τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h2 h4 h7 h14 h28
  rw [form_eta,h1,h2,h4,h7,h14,h28]
  let z : ℂ := (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12
  have he :
      Complex.exp (z*(aa i:ℂ)) *
      Complex.exp (z*((2*bb i:ℕ):ℂ)) *
      Complex.exp (z*((4*cc i:ℕ):ℂ)) *
      Complex.exp (z*((7*dd i:ℕ):ℂ)) *
      Complex.exp (z*((14*ee i:ℕ):ℂ)) *
      Complex.exp (z*((28*ff i:ℕ):ℂ)) =
        qnome τ^(ss i) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (aa i:ℂ)+2*(bb i:ℂ)+4*(cc i:ℂ)+7*(dd i:ℂ)+
        14*(ee i:ℂ)+28*(ff i:ℂ)=24*(ss i:ℂ) := by exact_mod_cast row_exponent i
    dsimp [z]
    push_cast at hc ⊢
    linear_combination ((Real.pi:ℂ)*Complex.I*(τ:ℂ)/12)*hc
  unfold rowDisk
  rw [← he]
  simp only [pow_one]
  dsimp [z]
  push_cast
  ring

private def qexp (f : MF) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f:ℍ → ℂ)

private theorem qexp_row (i : Fin 5) :
    qexp (form i) = rowPS ℂ i := by
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 28)
    (fun τ => by
      have h := realizes_row i (qnome τ) (qnome_lt τ)
      rw [← form_apply] at h
      simpa only [Realizes,qnome,smul_eq_mul] using h) n).symm

private def sc (n : ℕ) (f : MF) : MF := (n:ℂ) • f

private theorem qexp_add (f g : MF) :
    qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 28) f g

private theorem qexp_sub (f g : MF) :
    qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 28) f g

private theorem qexp_sc (n : ℕ) (f : MF) :
    qexp (sc n f)=(n:PowerSeries ℂ)*qexp f := by
  have hcoe : (↑(sc n f) : ℍ → ℂ) = (n:ℂ) • (f:ℍ → ℂ) := by
    funext τ
    rfl
  unfold qexp
  rw [hcoe,ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 28) (n:ℂ) f,
    PowerSeries.smul_eq_C_mul,map_natCast]

private def mainForm : MF :=
  form 1 + form 2 - form 3 - sc 8 (form 4) - sc 49 (form 0)

private theorem qexp_main : qexp mainForm = residual ℂ := by
  simp only [mainForm,residual,qexp_add,qexp_sub,qexp_sc,qexp_row,Nat.cast_ofNat]

private theorem sturm_bound : SturmBound 28 16 = 64 := by
  have hp : (28:ℕ).primeFactors = {2,7} := by
    rw [show (28:ℕ)=2^2*7 by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^2 ≠ 0) (by decide : (7:ℕ) ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : mainForm = 0 := by
  refine sturm_theorem 28 16 (by decide) mainForm ?_
  intro n hn
  rw [sturm_bound] at hn
  change (qexp mainForm).coeff n=0
  rw [qexp_main]
  exact coeff_complex n hn

private theorem series_zero : residual ℂ = 0 := by
  have h : qexp mainForm=0 := by
    rw [main_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  rw [qexp_main] at h
  exact h

private theorem radd {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p+r) (a+b) := by
  unfold Realizes at *
  apply (hp.add hr).congr_fun
  intro n
  simp only [map_add,add_mul]

private theorem rsub {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p-r) (a-b) := by
  unfold Realizes at *
  apply (hp.sub hr).congr_fun
  intro n
  simp only [map_sub,sub_mul]

private theorem rscale (m : ℕ) {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) : Realizes q ((m:PowerSeries ℂ)*p) ((m:ℂ)*a) := by
  have h : Realizes q (PowerSeries.C (m:ℂ)*p) ((m:ℂ)*a) := by
    unfold Realizes at *
    apply (hp.mul_left (m:ℂ)).congr_fun
    intro n
    rw [PowerSeries.coeff_C_mul,mul_assoc]
  simpa only [map_natCast] using h


private theorem disk_zero (q : ℂ) (hq : ‖q‖<1) :
    rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
      8*rowDisk 4 q - 49*rowDisk 0 q=0 := by
  have hs : Realizes q (residual ℂ)
      (rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
        8*rowDisk 4 q - 49*rowDisk 0 q) := by
    simpa only [residual,Nat.cast_ofNat] using
      rsub (rsub (rsub (radd (realizes_row 1 q hq) (realizes_row 2 q hq))
        (realizes_row 3 q hq)) (rscale 8 (realizes_row 4 q hq)))
        (rscale 49 (realizes_row 0 q hq))
  rw [series_zero] at hs
  have hz : HasSum (fun _ : ℕ => (0:ℂ))
      (rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
        8*rowDisk 4 q - 49*rowDisk 0 q) := by
    simpa only [Realizes,map_zero,zero_mul] using hs
  exact hz.unique hasSum_zero

private lemma abs_lt (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma f_eq (q : ℝ) (hq : |q| < 1) :
    f q = qPochR q q := realP q q hq

private lemma f_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < f q := by
  rw [f_eq q (abs_lt q h0 h1)]
  exact qPochR_pos q q (abs_lt q h0 h1) (abs_lt q h0 h1)

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  rw [f_eq x hx,RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private def realRow (i : Fin 5) (q : ℝ) : ℝ :=
  q^(ss i) *
    f q^(aa i) *
    f (q^2)^(bb i) *
    f (q^4)^(cc i) *
    f (q^7)^(dd i) *
    f (q^14)^(ee i) *
    f (q^28)^(ff i)

private theorem rowDisk_real (i : Fin 5) (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowDisk i (q:ℂ) = (realRow i q : ℂ) := by
  have hd (d : ℕ) (hd : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(f (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  unfold rowDisk realRow
  rw [hd 1 (by decide),hd 2 (by decide),hd 4 (by decide),hd 7 (by decide),
    hd 14 (by decide),hd 28 (by decide)]
  simp only [pow_one]
  push_cast <;> ring

private theorem product_zero (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    realRow 1 q + realRow 2 q - realRow 3 q -
      8*realRow 4 q - 49*realRow 0 q = 0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have he := disk_zero (q:ℂ) hq
  rw [rowDisk_real 1 q h0 h1,rowDisk_real 2 q h0 h1,
    rowDisk_real 3 q h0 h1,rowDisk_real 4 q h0 h1,rowDisk_real 0 q h0 h1] at he
  exact_mod_cast he

private lemma oddEuler (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    qPochR q (q^2) = f q / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  apply (eq_div_iff (f_pos _ h20 h21).ne').2
  rw [f_eq q (abs_lt q h0 h1), f_eq (q^2) (abs_lt _ h20 h21)]
  exact (qPochR_self_even_odd q (abs_lt q h0 h1)).symm

private lemma thetaEuler (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2 * q^((1:ℝ)/4) * f (q^4)^2 / f (q^2) ∧
    thetaThree q = f (q^2)^5 / (f q^2 * f (q^4)^2) ∧
    thetaFour q = f q^2 / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h2 := abs_lt (q^2) h20 h21
  have h4 := abs_lt (q^4) h40 h41
  have hf1 := f_pos q h0 h1
  have hf2 := f_pos (q^2) h20 h21
  have hf4 := f_pos (q^4) h40 h41
  have hpow : (q^2)^2 = q^4 := by ring
  have hW : qPochR (-(q^2)) (q^2) = f (q^4) / f (q^2) := by
    apply (eq_div_iff hf2.ne').2
    rw [f_eq (q^2) h2, f_eq (q^4) h4, ← hpow]
    exact qPochR_neg_mul_self (q^2) h2
  have hUV : qPochR (-q) (q^2) * qPochR q (q^2) =
      qPochR (q^2) ((q^2)^2) := by
    unfold qPochR
    rw [← (qPochR_multipliable (-q) (q^2) h2).tprod_mul
        (qPochR_multipliable q (q^2) h2)]
    apply tprod_congr
    intro n
    rw [show ((q^2)^2)^n = ((q^2)^n)^2 by
      rw [← pow_mul (q^2) 2 n, ← pow_mul (q^2) n 2, Nat.mul_comm 2 n]]
    ring
  have hU : qPochR (-q) (q^2) = f (q^2)^2 / (f q * f (q^4)) := by
    rw [oddEuler q h0 h1, oddEuler (q^2) h20 h21, hpow] at hUV
    apply (eq_div_iff (mul_ne_zero hf1.ne' hf4.ne')).2
    calc
      _ = (qPochR (-q) (q^2) * (f q / f (q^2))) *
          (f (q^2) * f (q^4)) := by field_simp [hf2.ne'] <;> ring
      _ = _ := by rw [hUV]; field_simp [hf4.ne'] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1, realP (q^2) (q^2) h2,
      realP (-(q^2)) (q^2) h2, ← f_eq (q^2) h2, hW]
    field_simp [hf2.ne'] <;> ring
  · rw [thetaThree_product q h0 h1, realP (q^2) (q^2) h2,
      realP (-q) (q^2) h2, ← f_eq (q^2) h2, hU]
    field_simp [hf1.ne', hf4.ne'] <;> ring
  · rw [thetaFour_product q h0 h1, realP (q^2) (q^2) h2,
      realP q (q^2) h2, ← f_eq (q^2) h2, oddEuler q h0 h1]
    field_simp [hf2.ne'] <;> ring

/-- The multiplier formula with the positive cube root of the product
of the three theta ratios represented by t. -/
theorem theta_multiplier (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := thetaTwo q / thetaTwo (q^7)
    let y := thetaFour q / thetaFour (q^7)
    let z := thetaThree q / thetaThree (q^7)
    ∃ t : ℝ, 0 < t ∧ x*y*z=t^3 ∧
      z^2*(x^2+y^2)-x^2*y^2-8*t^4=49 := by
  let x := thetaTwo q / thetaTwo (q^7)
  let y := thetaFour q / thetaFour (q^7)
  let z := thetaThree q / thetaThree (q^7)
  let g := q^((1:ℝ)/4)
  have hg : 0 < g := Real.rpow_pos_of_pos h0 _
  have hg4 : g^4=q := by
    change (q^((1:ℝ)/4))^4=q
    rw [← Real.rpow_mul_natCast h0.le _ 4,
      show ((1:ℝ)/4)*((4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have hg7 : (q^7)^((1:ℝ)/4)=g^7 := by
    calc
      _ = q^(((7:ℕ):ℝ)*((1:ℝ)/4)) :=
        (Real.rpow_natCast_mul h0.le 7 (1/4)).symm
      _ = q^(((1:ℝ)/4)*((7:ℕ):ℝ)) := by rw [mul_comm]
      _ = g^7 := Real.rpow_mul_natCast h0.le _ 7
  let A := f q
  let B := f (q^2)
  let C := f (q^4)
  let D := f (q^7)
  let E := f (q^14)
  let F := f (q^28)
  have hFpos (n : ℕ) (hn : n ≠ 0) : 0 < f (q^n) :=
    f_pos _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have hA : 0 < A := f_pos q h0 h1
  have hB : 0 < B := hFpos 2 (by decide)
  have hC : 0 < C := hFpos 4 (by decide)
  have hD : 0 < D := hFpos 7 (by decide)
  have hE : 0 < E := hFpos 14 (by decide)
  have hF : 0 < F := hFpos 28 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler q h0 h1
  obtain ⟨ht2',ht3',ht4'⟩ := thetaEuler (q^7) (pow_pos h0 7)
    (pow_lt_one₀ h0.le h1 (by decide))
  simp only [show (q^7)^2=q^14 by ring,show (q^7)^4=q^28 by ring]
    at ht2' ht3' ht4'
  have hx : x = (C)^2*E/(g^6*B*F^2) := by
    change thetaTwo q/thetaTwo (q^7) = _
    rw [ht2,ht2',hg7]
    change (2*g*(C)^2/B)/(2*g^7*F^2/E) = _
    field_simp [hg.ne',hB.ne',hE.ne',hF.ne'] <;> ring
  have hy : y = A^2*E/(B*D^2) := by
    change thetaFour q/thetaFour (q^7) = _
    rw [ht4,ht4']
    change (A^2/B)/(D^2/E) = _
    field_simp [hB.ne',hD.ne',hE.ne'] <;> ring
  have hz : z = B^5*D^2*F^2/(A^2*(C)^2*E^5) := by
    change thetaThree q/thetaThree (q^7) = _
    rw [ht3,ht3']
    change (B^5/(A^2*(C)^2))/(E^5/(D^2*F^2)) = _
    field_simp [hA.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
  let t := B/(g^2*E)
  have ht : 0 < t := div_pos hB (mul_pos (pow_pos hg _) hE)
  have he := product_zero q h0 h1
  change
    q^11*A^0*B^12*(C)^4*D^8*E^4*F^4 +
      q^14*A^4*B^12*(C)^0*D^4*E^4*F^8 -
      q^11*A^8*B^0*(C)^8*D^0*E^16*F^0 -
      8*(q^12*A^4*B^8*(C)^4*D^4*E^8*F^4) -
      49*(q^14*A^4*B^4*(C)^4*D^4*E^12*F^4)=0 at he
  simp only [pow_zero,mul_one,one_mul] at he
  rw [← hg4] at he
  let M := (g^4)^14*A^4*B^4*(C)^4*D^4*E^12*F^4
  have hM : 0 < M := by dsimp only [M]; positivity
  change ∃ t : ℝ, 0 < t ∧ x*y*z=t^3 ∧ z^2*(x^2+y^2)-x^2*y^2-8*t^4=49
  refine ⟨t,ht,?_,?_⟩
  · rw [hx,hy,hz]
    dsimp only [t]
    field_simp [hg.ne',hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
  · have hrow1 : M*(z^2*x^2) = (g^4)^11*B^12*(C)^4*D^8*E^4*F^4 := by
      rw [hx,hz]
      dsimp only [M]
      field_simp [hg.ne',hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow2 : M*(z^2*y^2) = (g^4)^14*A^4*B^12*D^4*E^4*F^8 := by
      rw [hy,hz]
      dsimp only [M]
      field_simp [hg.ne',hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow3 : M*(x^2*y^2) = (g^4)^11*A^8*(C)^8*E^16 := by
      rw [hx,hy]
      dsimp only [M]
      field_simp [hg.ne',hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow4 : M*t^4 = (g^4)^12*A^4*B^8*(C)^4*D^4*E^8*F^4 := by
      dsimp only [M,t]
      field_simp [hg.ne',hE.ne'] <;> ring
    apply mul_left_cancel₀ hM.ne'
    calc
      M*(z^2*(x^2+y^2)-x^2*y^2-8*t^4) =
          M*(z^2*x^2)+M*(z^2*y^2)-M*(x^2*y^2)-8*(M*t^4) := by ring
      _ = M*49 := by
        rw [hrow1,hrow2,hrow3,hrow4]
        dsimp only [M]
        linear_combination he

theorem uniform (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = (thetaTwo (nome a)/thetaThree (nome a))^4 ∧
      1-a = (thetaFour (nome a)/thetaThree (nome a))^4 ∧
      ch17K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hK (x : ℝ) (hx : 0 ≤ x) :
      completeEllipticK (Real.sqrt x) = ch17K x := by
    unfold completeEllipticK ch17K
    rw [Real.sq_sqrt hx]
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hnome : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc,hK a ha0.le,hK (1-a) (sub_nonneg.mpr ha1.le)]
    change Real.exp (-Real.pi*(ch17K (1-a)/ch17K a)) =
      Real.exp (-Real.pi*ch17K (1-a)/ch17K a)
    congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hka,hca,hkaK⟩ := h
  refine ⟨hq0,hq1,?_,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha0.le).symm
      _ = _ := by rw [hka]; unfold thetaModulus; ring
  · calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [← hc,hca]; unfold thetaComplement; ring
  · exact (hK a ha0.le).symm.trans hkaK

theorem sqrt_fourth (x : ℝ) : Real.sqrt (x^4)=x^2 := by
  rw [show x^4=(x^2)^2 by ring,Real.sqrt_sq (sq_nonneg x)]

theorem cube_root (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^3) (1/3 : ℝ)=x := by
  have h := (Real.rpow_natCast_mul hx 3 ((1:ℝ)/3)).symm
  rw [show ((3:ℕ):ℝ)*((1:ℝ)/3)=1 by norm_num,Real.rpow_one] at h
  exact h

end

end Entry17323bAux

open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter17 (nome K)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter17 (nome K)
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 7 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (49 / (m ^ 2)) = ((((Real.sqrt (a / b)) + (Real.sqrt ((1 - a) / (1 - b)))) - (Real.sqrt ((a * (1 - a)) / (b * (1 - b))))) - (8 * (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 3 : ℝ)))) := by
  have hratio : (7 : ℝ) * (K (1-a)/K a) = K (1-b)/K b := by
    change ((7:ℕ):ℝ)*K (1-a)/K a = K (1-b)/K b at hdegree
    simpa only [Nat.cast_ofNat,mul_div_assoc] using hdegree
  have hn : nome b = nome a^7 := by
    unfold nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat,mul_div_assoc]
    rw [← hratio]
    ring
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac,hKa⟩ := Entry17323bAux.uniform a ha0 ha1
  obtain ⟨_,_,hbb,hbc,hKb⟩ := Entry17323bAux.uniform b hb0 hb1
  rw [hn] at hbb hbc hKb
  change 0 < q at hq0
  change q < 1 at hq1
  change a = (thetaTwo q/thetaThree q)^4 at haa
  change 1-a = (thetaFour q/thetaThree q)^4 at hac
  change b = (thetaTwo (q^7)/thetaThree (q^7))^4 at hbb
  change 1-b = (thetaFour (q^7)/thetaThree (q^7))^4 at hbc
  change ch17K a = Real.pi/2*thetaThree q^2 at hKa
  change ch17K b = Real.pi/2*thetaThree (q^7)^2 at hKb
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos (q^7) (pow_pos hq0 7)
    (pow_lt_one₀ hq0.le hq1 (by decide))
  let x := thetaTwo q/thetaTwo (q^7)
  let y := thetaFour q/thetaFour (q^7)
  let z := thetaThree q/thetaThree (q^7)
  have hx0 : 0 < x := div_pos hq2 hr2
  have hy0 : 0 < y := div_pos hq4 hr4
  have hz0 : 0 < z := div_pos hq3 hr3
  obtain ⟨t,ht0,hxyz,hpoly⟩ := Entry17323bAux.theta_multiplier q hq0 hq1
  change x*y*z=t^3 at hxyz
  change z^2*(x^2+y^2)-x^2*y^2-8*t^4=49 at hpoly
  have hrat1 : a/b=(x/z)^4 := by
    rw [haa,hbb]
    dsimp only [x,z]
    field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
  have hrat2 : (1-a)/(1-b)=(y/z)^4 := by
    rw [hac,hbc]
    dsimp only [y,z]
    field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
  have hrat3 : (a*(1-a))/(b*(1-b))=((x/z)*(y/z))^4 := by
    calc
      _ = (a/b)*((1-a)/(1-b)) := by
        field_simp [hb0.ne',(sub_pos.mpr hb1).ne'] <;> ring
      _ = _ := by rw [hrat1,hrat2,mul_pow]
  have hrat3' : (a*(1-a))/(b*(1-b))=(t^4/z^4)^3 := by
    rw [hrat3]
    calc
      _ = (x*y*z)^4/z^12 := by field_simp [hz0.ne'] <;> ring
      _ = _ := by rw [hxyz]; field_simp [hz0.ne'] <;> ring
  have hroot3 : Real.rpow ((a*(1-a))/(b*(1-b))) (1/3:ℝ) = t^4/z^4 := by
    rw [hrat3']
    exact Entry17323bAux.cube_root _ (div_nonneg (pow_nonneg ht0.le _) (pow_nonneg hz0.le _))
  have hm : ch17K a/ch17K b=z^2 := by
    rw [hKa,hKb]
    dsimp only [z]
    field_simp [hr3.ne',Real.pi_ne_zero] <;> ring
  dsimp only
  rw [hroot3,hm,hrat1,hrat2,hrat3]
  simp only [Entry17323bAux.sqrt_fourth]
  rw [show (z^2)^2=z^4 by ring]
  apply mul_right_cancel₀ (pow_ne_zero 4 hz0.ne')
  calc
    (49/z^4)*z^4=49 := by field_simp [hz0.ne']
    _ = z^2*(x^2+y^2)-x^2*y^2-8*t^4 := hpoly.symm
    _ = _ := by field_simp [hz0.ne'] <;> ring