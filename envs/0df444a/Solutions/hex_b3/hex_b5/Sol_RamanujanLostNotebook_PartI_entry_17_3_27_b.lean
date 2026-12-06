-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_27_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:02:43.700585+00:00
-- url     : https://prove2.me/submissions/8efe7fc8-7933-4b85-80f2-587decfad57c

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_27_b`

Title: Degree-25 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.27, p. 392.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace E17327b

open RNotes
open RNotes.PartI.Chapter15.Entry1591Series
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartI.Chapter02 (qPochR qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Complex UpperHalfPlane
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-! The four terms of the multiplier identity, after multiplication
by the common denominator (row 4), are holomorphic eta products
of weight six at level 100. -/

private def exps25 (i : Fin 5) (d : ℕ) : ℕ :=
  if d = 1 then ![0,1,2,1,1] i else
  if d = 2 then ![3,3,0,2,1] i else
  if d = 4 then ![1,0,2,1,1] i else
  if d = 5 then ![1,1,1,1,1] i else
  if d = 20 then ![1,1,1,1,1] i else
  if d = 25 then ![3,2,1,2,2] i else
  if d = 50 then ![1,1,4,2,3] i else
  if d = 100 then ![2,3,1,2,2] i else
  0

private def expsZ25 (i : Fin 5) (d : ℕ) : ℤ := (exps25 i d : ℤ)

private def shift25 (i : Fin 5) : ℕ := ![15,18,15,16,18] i

private lemma div100 : (100 : ℕ).divisors = {1,2,4,5,10,20,25,50,100} := by
  decide +kernel

private theorem criterion25 (i : Fin 5) : EtaQuotientCriterion 100 (expsZ25 i) 6 := by
  refine ⟨by decide, by decide, ?_, ⟨3, by norm_num⟩, ?_, ?_,
    ⟨(![5000000,5000000,5000000,5000000,25000000] i : ℚ), ?_⟩, ?_⟩
  · apply (etaQuotientWeight_eq_iff 100 (expsZ25 i) 6).2
    rw [div100]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div100]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div100]
    fin_cases i <;> decide +kernel
  · fin_cases i <;> norm_num [etaCharacterArgument, div100, expsZ25, exps25,
      Finset.prod_insert, zpow_natCast, zpow_ofNat,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold expsZ25
    positivity

private lemma bound100 : SturmBound 100 6 = 90 := by
  have hp : (100 : ℕ).primeFactors = {2, 5} := by
    rw [show (100 : ℕ) = 2^2 * 5^2 by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^2 ≠ 0)
        (by norm_num : (5:ℕ)^2 ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0),
      Nat.primeFactors_pow 5 (by decide : (2:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)] <;> decide
  norm_num [SturmBound, Gamma0_index, gamma0Rad, hp, Finset.prod_insert]

private def ps25 (R : Type*) [CommRing R] (i : Fin 5) : PowerSeries R :=
  PowerSeries.X ^ (shift25 i)
    * (epD R 1 (by decide)) ^ (exps25 i 1)
    * (epD R 2 (by decide)) ^ (exps25 i 2)
    * (epD R 4 (by decide)) ^ (exps25 i 4)
    * (epD R 5 (by decide)) ^ (exps25 i 5)
    * (epD R 20 (by decide)) ^ (exps25 i 20)
    * (epD R 25 (by decide)) ^ (exps25 i 25)
    * (epD R 50 (by decide)) ^ (exps25 i 50)
    * (epD R 100 (by decide)) ^ (exps25 i 100)

private def finite25 (i : Fin 5) : PowerSeries ℤ :=
  PowerSeries.X ^ (shift25 i)
    * (epN ℤ 1 (count 1)) ^ (exps25 i 1)
    * (epN ℤ 2 (count 2)) ^ (exps25 i 2)
    * (epN ℤ 4 (count 4)) ^ (exps25 i 4)
    * (epN ℤ 5 (count 5)) ^ (exps25 i 5)
    * (epN ℤ 20 (count 20)) ^ (exps25 i 20)
    * (epN ℤ 25 (count 25)) ^ (exps25 i 25)
    * (epN ℤ 50 (count 50)) ^ (exps25 i 50)
    * (epN ℤ 100 (count 100)) ^ (exps25 i 100)

private def vec25 (i : Fin 5) : List ℤ :=
  (block96 100 (exps25 i 100) (count 100)
    (block96 50 (exps25 i 50) (count 50)
    (block96 25 (exps25 i 25) (count 25)
    (block96 20 (exps25 i 20) (count 20)
    (block96 5 (exps25 i 5) (count 5)
    (block96 4 (exps25 i 4) (count 4)
    (block96 2 (exps25 i 2) (count 2)
    (block96 1 (exps25 i 1) (count 1)
    (seed96 (shift25 i))))))))))

private theorem agrees25 (i : Fin 5) : Agrees (ps25 ℤ i) (finite25 i) := by
  unfold ps25 finite25
  exact (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _)
    (agrees_pow (epD_agrees 1 (by decide)) _))
    (agrees_pow (epD_agrees 2 (by decide)) _))
    (agrees_pow (epD_agrees 4 (by decide)) _))
    (agrees_pow (epD_agrees 5 (by decide)) _))
    (agrees_pow (epD_agrees 20 (by decide)) _))
    (agrees_pow (epD_agrees 25 (by decide)) _))
    (agrees_pow (epD_agrees 50 (by decide)) _))
    (agrees_pow (epD_agrees 100 (by decide)) _))

private theorem vec_rep25 (i : Fin 5) : Rep (vec25 i) (finite25 i) := by
  unfold vec25 finite25
  exact (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
    (seed96_rep _)))))))))

private theorem ps_map25 (i : Fin 5) :
    PowerSeries.map (Int.castRingHom ℂ) (ps25 ℤ i) = ps25 ℂ i := by
  simp [ps25, epD, ep, PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem vec_repC25 (i : Fin 5) : RepC (vec25 i) (ps25 ℂ i) := by
  intro n hn
  have h := vec_rep25 i n hn
  have h' : RNotes.PartI.Chapter15.Entry1591Series.read (vec25 i) n =
      (finite25 i).coeff n := by
    unfold RNotes.PartI.Chapter15.Entry1591Series.read
    rw [h] <;> rfl
  rw [← ps_map25, PowerSeries.coeff_map, agrees25 i n hn, h'] <;> rfl

private def data25 (i : Fin 5) : List ℤ :=
  ![[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-3,0,-1,-1,8,3,-1,1,-3,-8,-4,1,-4,2,-1,7,1,5,18,-7,7,0,-3,-18,-10,6,-7,10,-25,-13,-9,9,26,20,20,2,15,-15,-10,25,-2,-15,-26,-24,2,-47,6,-14,55,60,7,-3,-46,94,-37,-17,-56,-59,-24,32,29,-29,126,-20,-48,-51,49,35,-60,28,103,19,42,-80,-107,-1,99,69,-120,2],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,-4,3,3,0,6,-3,-8,-6,-2,1,3,14,10,-2,-10,11,-12,-14,9,-18,8,-10,-2,0,10,35,12,6,-26,16,-5,-5,-12,-12,0,-60,-10,14,24,29,4,12,8,22,16,-61,50,44,22,-41,-89,-42,-46,50,-84,51,82,48,-18,36,80,-78,-47,-64,30,-32,28,-12,-70,82,170,-87,-62,-38,44,100,-88],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-1,2,-1,5,2,-3,-7,-3,-1,0,10,3,6,-10,9,-1,-7,7,-16,-11,-9,18,-5,10,6,8,11,-4,5,-7,-1,1,-2,-20,-14,-20,1,-9,30,19,24,-37,12,40,-14,17,-24,8,-11,40,-43,-47,-24,10,-11,19,58,15,22,2,-41,-9,-14,-60,-68,9,135,-19,68,40,37,-57,26,-80,-67,29,-13,15,-80,52],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,-3,2,0,2,7,-2,-5,-5,-3,-5,3,8,5,2,-1,13,-11,5,1,-19,-2,-8,0,-18,13,11,17,5,-12,14,1,22,5,2,-20,-29,-18,-20,-2,24,-2,-12,-20,44,17,-24,37,5,70,-8,-7,-84,-15,16,-61,-2,1,45,1,89,-9,18,0,-64,-81,-30,82,0,-102,82,103,-26,-10,-76,-11,17,84,-20,11],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,-2,1,-1,2,4,1,-2,-2,-2,-5,1,0,4,-4,2,7,-2,8,-1,0,-4,2,-6,-8,-2,-1,6,-6,-4,0,5,5,10,12,6,-12,0,-12,10,3,-4,-12,-18,20,-16,-1,-14,22,16,21,5,-20,8,-12,-32,-17,22,-12,-4,28,24,14,11,-18,-16,-32,44,-22,-40,30,38,5,-14,8,-14,20,-32]] i

-- Kernel-checked equality with the finite Euler-product coefficients.
set_option maxHeartbeats 0 in
private theorem vec_eq25_0 : vec25 0 = data25 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem vec_eq25_1 : vec25 1 = data25 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem vec_eq25_2 : vec25 2 = data25 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem vec_eq25_3 : vec25 3 = data25 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem vec_eq25_4 : vec25 4 = data25 4 := by
  decide +kernel

private theorem data_zero25 :
    ∀ n : Fin 91,
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 0) n.val + RNotes.PartI.Chapter15.Entry1591Series.read (data25 1) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 2) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 3) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 3) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 4) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 4) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 4) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 4) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data25 4) n.val = 0 := by
  decide +kernel

private theorem small_coeff25 (n : ℕ) (hn : n ≤ 90) :
    (ps25 ℂ 0 + ps25 ℂ 1 - ps25 ℂ 2 - ps25 ℂ 3 - ps25 ℂ 3 - ps25 ℂ 4 - ps25 ℂ 4 - ps25 ℂ 4 - ps25 ℂ 4 - ps25 ℂ 4).coeff n = 0 := by
  have hn' : n ≤ cutoff := by unfold cutoff; omega
  have h := data_zero25 ⟨n, by omega⟩
  have h0 := vec_repC25 0 n hn'
  rw [vec_eq25_0] at h0
  have h1 := vec_repC25 1 n hn'
  rw [vec_eq25_1] at h1
  have h2 := vec_repC25 2 n hn'
  rw [vec_eq25_2] at h2
  have h3 := vec_repC25 3 n hn'
  rw [vec_eq25_3] at h3
  have h4 := vec_repC25 4 n hn'
  rw [vec_eq25_4] at h4
  simp only [map_add, map_sub]
  rw [← h0, ← h1, ← h2, ← h3, ← h4]
  exact_mod_cast h

private def qp25 (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp25 (z : ℂ) : qp25 z = Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) := by
  simp [qp25, Function.Periodic.qParam]

private lemma qp_scale25 (d : ℕ) (z : ℂ) : qp25 ((d:ℂ)*z) = qp25 z^d := by
  rw [qp_exp25, qp_exp25, ← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def phase25 (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*z/12)

private lemma phase24_25 (z : ℂ) : phase25 z^24 = qp25 z := by
  rw [qp_exp25]
  unfold phase25
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale25 (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z) = phase25 z^d * eulerDisk643 (qp25 z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*Complex.I*((d:ℂ)*z)/12) = phase25 z^d := by
    unfold phase25
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z) = qp25 z^d := by
    rw [← qp_scale25]
    simp [EtaProductPhase.q, qp_exp25]
  rw [EtaSTTransform.eta_eq_etaProduct, EtaProductPhase.etaProduct, hp, hq]
  rfl

private lemma eta_one25 (z : ℂ) :
    ModularForm.eta z = phase25 z * eulerDisk643 (qp25 z) := by
  simpa only [Nat.cast_one, one_mul, pow_one] using eta_scale25 1 z

private def disk25 (i : Fin 5) (q : ℂ) : ℂ :=
  q ^ (shift25 i)
    * (eulerDisk643 (q ^ 1)) ^ (exps25 i 1)
    * (eulerDisk643 (q ^ 2)) ^ (exps25 i 2)
    * (eulerDisk643 (q ^ 4)) ^ (exps25 i 4)
    * (eulerDisk643 (q ^ 5)) ^ (exps25 i 5)
    * (eulerDisk643 (q ^ 20)) ^ (exps25 i 20)
    * (eulerDisk643 (q ^ 25)) ^ (exps25 i 25)
    * (eulerDisk643 (q ^ 50)) ^ (exps25 i 50)
    * (eulerDisk643 (q ^ 100)) ^ (exps25 i 100)

private theorem row_value25 (i : Fin 5) (z : ℍ) :
    etaQuotient 100 (expsZ25 i) (z:ℂ) = disk25 i (qp25 (z:ℂ)) := by
  have hz10 : exps25 i 10 = 0 := by simp [exps25]
  have hrow : etaQuotient 100 (expsZ25 i) (z:ℂ) =
      ModularForm.eta (z:ℂ)^(exps25 i 1) *
      ModularForm.eta (2*(z:ℂ))^(exps25 i 2) *
      ModularForm.eta (4*(z:ℂ))^(exps25 i 4) *
      ModularForm.eta (5*(z:ℂ))^(exps25 i 5) *
      ModularForm.eta (20*(z:ℂ))^(exps25 i 20) *
      ModularForm.eta (25*(z:ℂ))^(exps25 i 25) *
      ModularForm.eta (50*(z:ℂ))^(exps25 i 50) *
      ModularForm.eta (100*(z:ℂ))^(exps25 i 100) := by
    rw [etaQuotient, div100]
    norm_num [Finset.prod_insert, expsZ25, _root_.zpow_natCast, hz10] <;> ring
  have h2 := eta_scale25 2 (z:ℂ)
  have h4 := eta_scale25 4 (z:ℂ)
  have h5 := eta_scale25 5 (z:ℂ)
  have h20 := eta_scale25 20 (z:ℂ)
  have h25 := eta_scale25 25 (z:ℂ)
  have h50 := eta_scale25 50 (z:ℂ)
  have h100 := eta_scale25 100 (z:ℂ)
  simp only [Nat.cast_ofNat] at h2 h4 h5 h20 h25 h50 h100
  rw [hrow, eta_one25 (z:ℂ), h2, h4, h5, h20, h25, h50, h100]
  have hphase : qp25 (z:ℂ) ^ (shift25 i) =
      phase25 (z:ℂ) ^ (24 * shift25 i) := by
    rw [← phase24_25, pow_mul]
  unfold disk25
  rw [hphase]
  fin_cases i <;>
    norm_num [exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem realizes25 (i : Fin 5) (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes q (ps25 ℂ i) (disk25 i q) := by
  unfold ps25 disk25
  exact (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q (shift25 i))
    (realizes_pow (realizes_epD q hq 1 (by decide)) (exps25 i 1)))
    (realizes_pow (realizes_epD q hq 2 (by decide)) (exps25 i 2)))
    (realizes_pow (realizes_epD q hq 4 (by decide)) (exps25 i 4)))
    (realizes_pow (realizes_epD q hq 5 (by decide)) (exps25 i 5)))
    (realizes_pow (realizes_epD q hq 20 (by decide)) (exps25 i 20)))
    (realizes_pow (realizes_epD q hq 25 (by decide)) (exps25 i 25)))
    (realizes_pow (realizes_epD q hq 50 (by decide)) (exps25 i 50)))
    (realizes_pow (realizes_epD q hq 100 (by decide)) (exps25 i 100)))

private theorem eta_identity25 (z : ℍ) :
    etaQuotient 100 (expsZ25 0) (z:ℂ) + etaQuotient 100 (expsZ25 1) (z:ℂ) -
    etaQuotient 100 (expsZ25 2) (z:ℂ) -
    etaQuotient 100 (expsZ25 3) (z:ℂ) -
    etaQuotient 100 (expsZ25 3) (z:ℂ) -
    etaQuotient 100 (expsZ25 4) (z:ℂ) -
    etaQuotient 100 (expsZ25 4) (z:ℂ) -
    etaQuotient 100 (expsZ25 4) (z:ℂ) -
    etaQuotient 100 (expsZ25 4) (z:ℂ) -
    etaQuotient 100 (expsZ25 4) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 5 =>
    etaQuotientModularCriterion 100 (expsZ25 i) 6 (criterion25 i)
  let G : ModularForm (Gamma0Real 100) 6 :=
    F 0 + F 1 - F 2 - F 3 - F 3 - F 4 - F 4 - F 4 - F 4 - F 4
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 100)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 100) 6
  have hp := gamma0_one_mem_strictPeriods 100
  have hrow (i : Fin 5) : UpperHalfPlane.qExpansion 1 (F i) = ps25 ℂ i := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := F i)
      (c := fun m => (ps25 ℂ i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hF i t, row_value25]
    have ht : ‖qp25 (t:ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) t.im_pos
    simpa only [Realizes, smul_eq_mul, qp25] using realizes25 i (qp25 (t:ℂ)) ht
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      UpperHalfPlane.qExpansion 1 (F 0) + UpperHalfPlane.qExpansion 1 (F 1) -
      UpperHalfPlane.qExpansion 1 (F 2) -
      UpperHalfPlane.qExpansion 1 (F 3) -
      UpperHalfPlane.qExpansion 1 (F 3) -
      UpperHalfPlane.qExpansion 1 (F 4) -
      UpperHalfPlane.qExpansion 1 (F 4) -
      UpperHalfPlane.qExpansion 1 (F 4) -
      UpperHalfPlane.qExpansion 1 (F 4) -
      UpperHalfPlane.qExpansion 1 (F 4) := by
    change Q (F 0 + F 1 - F 2 - F 3 - F 3 - F 4 - F 4 - F 4 - F 4 - F 4) =
      Q (F 0) + Q (F 1) - Q (F 2) - Q (F 3) - Q (F 3) - Q (F 4) - Q (F 4) - Q (F 4) - Q (F 4) - Q (F 4)
    simp only [map_sub, map_add]
  have hz : G = 0 := by
    apply sturm_theorem 100 6 (by decide)
    intro n hn
    rw [bound100] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n = 0
    rw [hGexp, hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
    exact small_coeff25 n hn
  have h := congrArg (fun g : ModularForm (Gamma0Real 100) 6 => g z) hz
  change F 0 z + F 1 z - F 2 z - F 3 z - F 3 z - F 4 z - F 4 z - F 4 z - F 4 z - F 4 z = 0 at h
  rw [hF 0 z, hF 1 z, hF 2 z, hF 3 z, hF 4 z] at h
  exact h

private theorem disk_identity25 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    disk25 0 q + disk25 1 q - disk25 2 q - disk25 3 q - disk25 3 q - disk25 4 q - disk25 4 q - disk25 4 q - disk25 4 q - disk25 4 q = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp25 (z:ℂ) = q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := eta_identity25 z
  rw [row_value25 0 z, row_value25 1 z, row_value25 2 z, row_value25 3 z,
    row_value25 4 z, hz] at h
  exact h

private abbrev E25 (q : ℝ) : ℝ := qPochR q q

private theorem euler_real25 {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x:ℂ) = (E25 x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 RNotes.qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [RNotes.qPochhammerFactor, pow_succ, mul_comm]

private def real25 (i : Fin 5) (q : ℝ) : ℝ :=
  q ^ (shift25 i)
    * (E25 (q ^ 1)) ^ (exps25 i 1)
    * (E25 (q ^ 2)) ^ (exps25 i 2)
    * (E25 (q ^ 4)) ^ (exps25 i 4)
    * (E25 (q ^ 5)) ^ (exps25 i 5)
    * (E25 (q ^ 20)) ^ (exps25 i 20)
    * (E25 (q ^ 25)) ^ (exps25 i 25)
    * (E25 (q ^ 50)) ^ (exps25 i 50)
    * (E25 (q ^ 100)) ^ (exps25 i 100)

private theorem disk_real25 (i : Fin 5) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    disk25 i (q:ℂ) = (real25 i q : ℂ) := by
  have hd (d : ℕ) (hd : d ≠ 0) :
      eulerDisk643 ((q:ℂ)^d) = (E25 (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real25 (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  simp only [disk25, real25, Complex.ofReal_mul, Complex.ofReal_pow,
    hd 1 (by decide), hd 2 (by decide), hd 4 (by decide), hd 5 (by decide), hd 20 (by decide), hd 25 (by decide), hd 50 (by decide), hd 100 (by decide)]

private theorem real_identity25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    real25 0 q + real25 1 q - real25 2 q - real25 3 q - real25 3 q - real25 4 q - real25 4 q - real25 4 q - real25 4 q - real25 4 q = 0 := by
  have hq : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h := disk_identity25 (q:ℂ) hq hq0
  rw [disk_real25 0 q h0 h1, disk_real25 1 q h0 h1,
    disk_real25 2 q h0 h1, disk_real25 3 q h0 h1, disk_real25 4 q h0 h1] at h
  exact_mod_cast h

private lemma realPoch_eq25 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma Epos25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E25 q := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  change 0 < qPochR q q
  rw [← realPoch_eq25 q q hq]
  exact realQPoch_pos q q hq hq

private lemma Epow_pos25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : 0 < E25 (q^d) :=
  Epos25 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hd)

private def P25 (q : ℝ) : ℝ :=
  E25 (q^2)^2 * E25 (q^25) / (q^3 * E25 q * E25 (q^50)^2)

private def Q25 (q : ℝ) : ℝ :=
  E25 (q^2)^2 * E25 (q^100) / (E25 (q^4) * E25 (q^50)^2)

private def R25 (q : ℝ) : ℝ :=
  E25 q * E25 (q^4) * E25 (q^50) /
    (q^3 * E25 (q^2) * E25 (q^25) * E25 (q^100))

private def T25 (q : ℝ) : ℝ :=
  E25 (q^2) / (q^2 * E25 (q^50))

private theorem quotient_identity25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P25 q + Q25 q - R25 q - 2*T25 q = 5 := by
  have hA := Epos25 q h0 h1
  have he2 := Epow_pos25 q h0 h1 2 (by decide)
  have he4 := Epow_pos25 q h0 h1 4 (by decide)
  have he5 := Epow_pos25 q h0 h1 5 (by decide)
  have he20 := Epow_pos25 q h0 h1 20 (by decide)
  have he25 := Epow_pos25 q h0 h1 25 (by decide)
  have he50 := Epow_pos25 q h0 h1 50 (by decide)
  have he100 := Epow_pos25 q h0 h1 100 (by decide)
  have hH : 0 < real25 4 q := by
    norm_num [real25, exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    positivity
  have ht0 : P25 q * real25 4 q = real25 0 q := by
    norm_num [P25, real25, exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', he2.ne', he4.ne', he25.ne', he50.ne', he100.ne'] <;> ring
  have ht1 : Q25 q * real25 4 q = real25 1 q := by
    norm_num [Q25, real25, exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', he2.ne', he4.ne', he25.ne', he50.ne', he100.ne'] <;> ring
  have ht2 : R25 q * real25 4 q = real25 2 q := by
    norm_num [R25, real25, exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', he2.ne', he4.ne', he25.ne', he50.ne', he100.ne'] <;> ring
  have ht3 : T25 q * real25 4 q = real25 3 q := by
    norm_num [T25, real25, exps25, shift25, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', he2.ne', he4.ne', he25.ne', he50.ne', he100.ne'] <;> ring
  apply mul_right_cancel₀ hH.ne'
  calc
    (P25 q + Q25 q - R25 q - 2*T25 q) * real25 4 q =
        P25 q * real25 4 q + Q25 q * real25 4 q -
          R25 q * real25 4 q - 2*(T25 q * real25 4 q) := by ring
    _ = 5 * real25 4 q := by
      rw [ht0, ht1, ht2, ht3]
      linarith only [real_identity25 q h0 h1]

private lemma theta_products25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2*q^((1:ℝ)/4)*(E25 (q^4))^2/E25 (q^2) ∧
    thetaThree q = (E25 (q^2))^5/((E25 q)^2*(E25 (q^4))^2) ∧
    thetaFour q = (E25 q)^2/E25 (q^2) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hE1 := (Epos25 q h0 h1).ne'
  have hE2 := (Epow_pos25 q h0 h1 2 (by decide)).ne'
  have hE4 := (Epow_pos25 q h0 h1 4 (by decide)).ne'
  have hodd := qPochR_self_even_odd q hq
  change E25 q = qPochR q (q^2)*E25 (q^2) at hodd
  have hv : qPochR q (q^2) = E25 q/E25 (q^2) :=
    (eq_div_iff hE2).2 hodd.symm
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  change E25 (-q) = qPochR (-q) (q^2)*E25 (q^2) at hn
  have hw0 := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2 = q^4 by ring] at hw0
  have hw1 : E25 (q^4) = qPochR (-(q^2)) (q^2)*E25 (q^2) := hw0.symm
  have hw : qPochR (-(q^2)) (q^2) = E25 (q^4)/E25 (q^2) :=
    (eq_div_iff hE2).2 hw1.symm
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change E25 (-q)*E25 q*E25 (q^4) = E25 (q^2)^3 at hthree
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2) = E25 (q^2)^2/(E25 q*E25 (q^4)) := by
    apply (eq_div_iff (mul_ne_zero hE1 hE4)).2
    apply mul_right_cancel₀ hE2
    linear_combination hthree
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq25 _ _ hq2]
    rw [hw]
    field_simp [hE2] <;> ring
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq25 _ _ hq2]
    rw [hu]
    field_simp [hE1, hE4] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq25 _ _ hq2]
    rw [hv]
    field_simp [hE2] <;> ring

private lemma same_sq25 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private theorem theta_identity25 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let u := thetaTwo q / thetaTwo (q^25)
    let v := thetaFour q / thetaFour (q^25)
    let w := thetaThree q / thetaThree (q^25)
    ∃ t : ℝ, 0 < t ∧ u*v*w = t^3 ∧
      5/w = Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2) - 2*(t/w) := by
  let u := thetaTwo q / thetaTwo (q^25)
  let v := thetaFour q / thetaFour (q^25)
  let w := thetaThree q / thetaThree (q^25)
  have hr0 : 0 < q^25 := pow_pos h0 _
  have hr1 : q^25 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨ht2, ht3, ht4⟩ := theta_constants_pos q h0 h1
  obtain ⟨hr2, hr3, hr4⟩ := theta_constants_pos (q^25) hr0 hr1
  have hu : 0 < u := div_pos ht2 hr2
  have hv : 0 < v := div_pos ht4 hr4
  have hw : 0 < w := div_pos ht3 hr3
  have hA := Epos25 q h0 h1
  have hB := Epow_pos25 q h0 h1 2 (by decide)
  have hD := Epow_pos25 q h0 h1 4 (by decide)
  have hC := Epow_pos25 q h0 h1 25 (by decide)
  have hJ := Epow_pos25 q h0 h1 50 (by decide)
  have hF := Epow_pos25 q h0 h1 100 (by decide)
  have hroot := Real.rpow_pos_of_pos h0 ((1:ℝ)/4)
  have hpower : (q^25)^((1:ℝ)/4) = q^6*q^((1:ℝ)/4) := by
    calc
      _ = q^(((25:ℕ):ℝ)*((1:ℝ)/4)) :=
        (Real.rpow_natCast_mul h0.le 25 ((1:ℝ)/4)).symm
      _ = q^(((6:ℕ):ℝ)+((1:ℝ)/4)) :=
        congrArg (fun y : ℝ => q^y) (by norm_num)
      _ = _ := by rw [Real.rpow_add h0, Real.rpow_natCast]
  obtain ⟨h2, h3, h4⟩ := theta_products25 q h0 h1
  obtain ⟨h2', h3', h4'⟩ := theta_products25 (q^25) hr0 hr1
  rw [hpower, show (q^25)^4 = q^100 by ring, show (q^25)^2 = q^50 by ring] at h2'
  rw [show (q^25)^4 = q^100 by ring, show (q^25)^2 = q^50 by ring] at h3'
  rw [show (q^25)^2 = q^50 by ring] at h4'
  have hp1 : 0 < P25 q := by unfold P25; positivity
  have hp2 : 0 < Q25 q := by unfold Q25; positivity
  have hp3 : 0 < R25 q := by unfold R25; positivity
  have hp4 : 0 < T25 q := by unfold T25; positivity
  have huw : u*w = (P25 q)^2 := by
    dsimp only [u, w, P25]
    rw [h2, h2', h3, h3']
    field_simp [h0.ne', hroot.ne', hA.ne', hB.ne', hD.ne', hC.ne',
      hJ.ne', hF.ne'] <;> ring
  have hvw : v*w = (Q25 q)^2 := by
    dsimp only [v, w, Q25]
    rw [h4, h4', h3, h3']
    field_simp [hA.ne', hB.ne', hD.ne', hC.ne', hJ.ne', hF.ne'] <;> ring
  have huv : u*v = (R25 q)^2 := by
    dsimp only [u, v, R25]
    rw [h2, h2', h4, h4']
    field_simp [h0.ne', hroot.ne', hA.ne', hB.ne', hD.ne', hC.ne',
      hJ.ne', hF.ne'] <;> ring
  have huvw : u*v*w = (T25 q)^3 := by
    dsimp only [u, v, w, T25]
    rw [h2, h2', h4, h4', h3, h3']
    field_simp [h0.ne', hroot.ne', hA.ne', hB.ne', hD.ne', hC.ne',
      hJ.ne', hF.ne'] <;> ring
  have hs1 : Real.sqrt (u/w)*w = P25 q := by
    apply same_sq25 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp1.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg hu.le hw.le)]
    calc
      u/w*w^2 = u*w := by field_simp [hw.ne'] <;> ring
      _ = (P25 q)^2 := huw
  have hs2 : Real.sqrt (v/w)*w = Q25 q := by
    apply same_sq25 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp2.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv.le hw.le)]
    calc
      v/w*w^2 = v*w := by field_simp [hw.ne'] <;> ring
      _ = (Q25 q)^2 := hvw
  have hs3 : Real.sqrt (u*v/w^2)*w = R25 q := by
    apply same_sq25 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp3.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hu.le hv.le) (sq_nonneg w))]
    calc
      u*v/w^2*w^2 = u*v := by field_simp [hw.ne'] <;> ring
      _ = (R25 q)^2 := huv
  change ∃ t : ℝ, 0 < t ∧ u*v*w = t^3 ∧
    5/w = Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2) - 2*(t/w)
  refine ⟨T25 q, hp4, huvw, ?_⟩
  apply mul_right_cancel₀ hw.ne'
  calc
    (5/w)*w = 5 := by field_simp [hw.ne']
    _ = P25 q + Q25 q - R25 q - 2*T25 q := (quotient_identity25 q h0 h1).symm
    _ = (Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2) -
        2*(T25 q/w))*w := by
      rw [sub_mul, sub_mul, add_mul, hs1, hs2, hs3]
      field_simp [hw.ne'] <;> ring

private lemma K_bridge25 (a : ℝ) (ha : 0 ≤ a) :
    ch17K a = completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome25 (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*(ch17K (1-a)/ch17K a))

private lemma uniform25 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome25 a ∧ nome25 a < 1 ∧
    Real.sqrt a = thetaModulus (nome25 a) ∧
    Real.sqrt (1-a) = thetaComplement (nome25 a) ∧
    ch17K a = Real.pi/2*thetaThree (nome25 a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a) = nome25 a := by
    unfold ellipticNome ratioNome nome25
    rw [hc, ← K_bridge25 (1-a) (sub_nonneg.mpr ha1.le), ← K_bridge25 a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0, hq1, hk, hkc, hK⟩ := h
  exact ⟨hq0, hq1, hk, hc.symm.trans hkc, (K_bridge25 a ha0.le).trans hK⟩

private lemma fourth25 (x y z : ℝ) (hx : 0 ≤ x)
    (h : Real.sqrt x = y^2/z^2) : x = (y/z)^4 := by
  calc
    x = (Real.sqrt x)^2 := (Real.sq_sqrt hx).symm
    _ = (y/z)^4 := by rw [h, ← div_pow]; ring

private lemma root8_of_fourth25 (x t : ℝ) (ht : 0 ≤ t) (h : x = t^4) :
    Real.rpow x (1/8:ℝ) = Real.sqrt t := by
  calc
    Real.rpow x (1/8:ℝ) = Real.rpow (t ^ (4:ℕ)) (1/8:ℝ) :=
      congrArg (fun s : ℝ => Real.rpow s (1/8:ℝ)) h
    _ = t ^ (((4:ℕ):ℝ)*(1/8:ℝ)) :=
      (Real.rpow_natCast_mul ht 4 (1/8:ℝ)).symm
    _ = t ^ (1/2:ℝ) :=
      congrArg (fun y : ℝ => t ^ y)
        (by norm_num : (((4:ℕ):ℝ)*(1/8:ℝ)) = (1/2:ℝ))
    _ = Real.sqrt t := (Real.sqrt_eq_rpow t).symm

private lemma root12_of_power25 (x t : ℝ) (ht : 0 ≤ t) (h : x = t^12) :
    Real.rpow x (1/12:ℝ) = t := by
  calc
    Real.rpow x (1/12:ℝ) = Real.rpow (t ^ (12:ℕ)) (1/12:ℝ) :=
      congrArg (fun s : ℝ => Real.rpow s (1/12:ℝ)) h
    _ = t ^ (((12:ℕ):ℝ)*(1/12:ℝ)) :=
      (Real.rpow_natCast_mul ht 12 (1/12:ℝ)).symm
    _ = t ^ (1:ℝ) :=
      congrArg (fun y : ℝ => t ^ y)
        (by norm_num : (((12:ℕ):ℝ)*(1/12:ℝ)) = (1:ℝ))
    _ = t := Real.rpow_one t

theorem finish (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 25 a b) :
    5 / Real.sqrt (ch17K a / ch17K b) =
      Real.rpow (a/b) (1/8:ℝ) + Real.rpow ((1-a)/(1-b)) (1/8:ℝ) -
        Real.rpow (a*(1-a)/(b*(1-b))) (1/8:ℝ) -
        2 * Real.rpow (a*(1-a)/(b*(1-b))) (1/12:ℝ) := by
  let q := nome25 a
  let r := nome25 b
  have hratio : ch17K (1-b)/ch17K b = 25*(ch17K (1-a)/ch17K a) := by
    change (25:ℝ)*ch17K (1-a)/ch17K a = ch17K (1-b)/ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r = q^25 := by
    dsimp only [r, q, nome25]
    rw [hratio, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0, hq1, hsa, hsca, hKa⟩ := uniform25 a ha0 ha1
  obtain ⟨hr0, hr1, hsb, hscb, hKb⟩ := uniform25 b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change Real.sqrt a = thetaModulus q at hsa
  change Real.sqrt (1-a) = thetaComplement q at hsca
  change Real.sqrt b = thetaModulus r at hsb
  change Real.sqrt (1-b) = thetaComplement r at hscb
  change ch17K a = Real.pi/2*thetaThree q^2 at hKa
  change ch17K b = Real.pi/2*thetaThree r^2 at hKb
  obtain ⟨hq2, hq3, hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2, hr3, hr4⟩ := theta_constants_pos r hr0 hr1
  let u := thetaTwo q / thetaTwo r
  let v := thetaFour q / thetaFour r
  let w := thetaThree q / thetaThree r
  have hu : 0 < u := div_pos hq2 hr2
  have hv : 0 < v := div_pos hq4 hr4
  have hw : 0 < w := div_pos hq3 hr3
  have ha4 : a = (thetaTwo q/thetaThree q)^4 :=
    fourth25 _ _ _ ha0.le hsa
  have hac4 : 1-a = (thetaFour q/thetaThree q)^4 :=
    fourth25 _ _ _ (sub_nonneg.mpr ha1.le) hsca
  have hb4 : b = (thetaTwo r/thetaThree r)^4 :=
    fourth25 _ _ _ hb0.le hsb
  have hbc4 : 1-b = (thetaFour r/thetaThree r)^4 :=
    fourth25 _ _ _ (sub_nonneg.mpr hb1.le) hscb
  have hm : ch17K a/ch17K b = w^2 := by
    rw [hKa, hKb]
    dsimp only [w]
    field_simp [Real.pi_ne_zero, hr3.ne'] <;> ring
  have hsm : Real.sqrt (ch17K a/ch17K b) = w := by
    rw [hm, Real.sqrt_sq hw.le]
  have hrat1 : a/b = (u/w)^4 := by
    rw [ha4, hb4]
    dsimp only [u, w]
    field_simp [hq3.ne', hr2.ne', hr3.ne'] <;> ring
  have hrat2 : (1-a)/(1-b) = (v/w)^4 := by
    rw [hac4, hbc4]
    dsimp only [v, w]
    field_simp [hq3.ne', hr4.ne', hr3.ne'] <;> ring
  have hrat3 : a*(1-a)/(b*(1-b)) = (u*v/w^2)^4 := by
    calc
      _ = (a/b)*((1-a)/(1-b)) := by
        field_simp [hb0.ne', (sub_pos.mpr hb1).ne'] <;> ring
      _ = (u/w)^4*(v/w)^4 := by rw [hrat1, hrat2]
      _ = _ := by rw [← mul_pow]; field_simp [hw.ne'] <;> ring
  have hR1 : Real.rpow (a/b) (1/8:ℝ) = Real.sqrt (u/w) :=
    root8_of_fourth25 _ _ (div_nonneg hu.le hw.le) hrat1
  have hR2 : Real.rpow ((1-a)/(1-b)) (1/8:ℝ) = Real.sqrt (v/w) :=
    root8_of_fourth25 _ _ (div_nonneg hv.le hw.le) hrat2
  have hR3 : Real.rpow (a*(1-a)/(b*(1-b))) (1/8:ℝ) =
      Real.sqrt (u*v/w^2) :=
    root8_of_fourth25 _ _ (div_nonneg (mul_nonneg hu.le hv.le) (sq_nonneg w)) hrat3
  have htheta := theta_identity25 q hq0 hq1
  dsimp only at htheta
  rw [← hn] at htheta
  obtain ⟨t, ht, hprod, heq⟩ := htheta
  change u*v*w = t^3 at hprod
  change 5/w = Real.sqrt (u/w) + Real.sqrt (v/w) -
    Real.sqrt (u*v/w^2) - 2*(t/w) at heq
  have htw : u*v/w^2 = (t/w)^3 := by
    calc
      _ = (u*v*w)/w^3 := by field_simp [hw.ne'] <;> ring
      _ = t^3/w^3 := congrArg (fun s : ℝ => s/w^3) hprod
      _ = _ := (div_pow t w 3).symm
  have hrat12 : a*(1-a)/(b*(1-b)) = (t/w)^12 := by
    rw [hrat3, htw]
    ring
  have hR4 : Real.rpow (a*(1-a)/(b*(1-b))) (1/12:ℝ) = t/w :=
    root12_of_power25 _ _ (div_nonneg ht.le hw.le) hrat12
  rw [hsm, hR1, hR2, hR3, hR4]
  exact heq

end
end E17327b

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 25 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (5 / (Real.sqrt m)) = ((((Real.rpow (a / b) (1 / 8 : ℝ)) + (Real.rpow ((1 - a) / (1 - b)) (1 / 8 : ℝ))) - (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 8 : ℝ))) - (2 * (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 12 : ℝ)))) := by
  exact E17327b.finish a b ha0 ha1 hb0 hb1 hdegree