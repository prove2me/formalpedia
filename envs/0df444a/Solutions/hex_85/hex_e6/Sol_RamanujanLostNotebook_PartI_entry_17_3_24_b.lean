-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_24_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:00:38.298784+00:00
-- url     : https://prove2.me/submissions/3cea8e1d-6385-4d29-ac9c-e4b263c75e4e

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_24_b`

Title: Degree-9 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.24, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace E17324b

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

/-! Four eta products on Gamma0(36), all of weight 6 and trivial character.
The last row is a common denominator for the three Euler quotients. -/

private def exps9 (i : Fin 4) (d : ℕ) : ℕ :=
  if d = 1 then ![0,1,2,1] i else
  if d = 2 then ![4,4,1,2] i else
  if d = 3 then ![2,2,2,2] i else
  if d = 4 then ![1,0,2,1] i else
  if d = 9 then ![2,1,0,1] i else
  if d = 12 then ![2,2,2,2] i else
  if d = 18 then ![0,0,3,2] i else
  if d = 36 then ![1,2,0,1] i else
  0

private def expsZ9 (i : Fin 4) (d : ℕ) : ℤ := (exps9 i d : ℤ)

private def shift9 (i : Fin 4) : ℕ := ![4,5,4,5] i

private lemma div36 : (36 : ℕ).divisors = {1,2,3,4,6,9,12,18,36} := by
  decide

private theorem criterion9 (i : Fin 4) : EtaQuotientCriterion 36 (expsZ9 i) 6 := by
  refine ⟨by decide, by decide, ?_, ⟨3, by norm_num⟩, ?_, ?_,
    ⟨(![15552,15552,15552,46656] i : ℚ), ?_⟩, ?_⟩
  · apply (etaQuotientWeight_eq_iff 36 (expsZ9 i) 6).2
    rw [div36]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div36]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div36]
    fin_cases i <;> decide +kernel
  · fin_cases i <;> norm_num [etaCharacterArgument, div36, expsZ9, exps9,
      Finset.prod_insert, zpow_natCast, zpow_ofNat]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold expsZ9
    positivity

private lemma bound36 : SturmBound 36 6 = 36 := by
  have hp : (36 : ℕ).primeFactors = {2, 3} := by
    rw [show (36 : ℕ) = 2^2 * 3^2 by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^2 ≠ 0)
        (by norm_num : (3:ℕ)^2 ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0),
      Nat.primeFactors_pow 3 (by decide : (2:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)] <;> decide
  norm_num [SturmBound, Gamma0_index, gamma0Rad, hp, Finset.prod_insert]

private def ps9 (R : Type*) [CommRing R] (i : Fin 4) : PowerSeries R :=
  PowerSeries.X ^ (shift9 i)
    * (epD R 1 (by decide)) ^ (exps9 i 1)
    * (epD R 2 (by decide)) ^ (exps9 i 2)
    * (epD R 3 (by decide)) ^ (exps9 i 3)
    * (epD R 4 (by decide)) ^ (exps9 i 4)
    * (epD R 9 (by decide)) ^ (exps9 i 9)
    * (epD R 12 (by decide)) ^ (exps9 i 12)
    * (epD R 18 (by decide)) ^ (exps9 i 18)
    * (epD R 36 (by decide)) ^ (exps9 i 36)

private def finite9 (i : Fin 4) : PowerSeries ℤ :=
  PowerSeries.X ^ (shift9 i)
    * (epN ℤ 1 (count 1)) ^ (exps9 i 1)
    * (epN ℤ 2 (count 2)) ^ (exps9 i 2)
    * (epN ℤ 3 (count 3)) ^ (exps9 i 3)
    * (epN ℤ 4 (count 4)) ^ (exps9 i 4)
    * (epN ℤ 9 (count 9)) ^ (exps9 i 9)
    * (epN ℤ 12 (count 12)) ^ (exps9 i 12)
    * (epN ℤ 18 (count 18)) ^ (exps9 i 18)
    * (epN ℤ 36 (count 36)) ^ (exps9 i 36)

private def vec9 (i : Fin 4) : List ℤ :=
  (block96 36 (exps9 i 36) (count 36)
      (block96 18 (exps9 i 18) (count 18)
      (block96 12 (exps9 i 12) (count 12)
      (block96 9 (exps9 i 9) (count 9)
      (block96 4 (exps9 i 4) (count 4)
      (block96 3 (exps9 i 3) (count 3)
      (block96 2 (exps9 i 2) (count 2)
      (block96 1 (exps9 i 1) (count 1)
      (seed96 (shift9 i))))))))))

private theorem agrees9 (i : Fin 4) : Agrees (ps9 ℤ i) (finite9 i) := by
  unfold ps9 finite9
  exact (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _)
      (agrees_pow (epD_agrees 1 (by decide)) _))
      (agrees_pow (epD_agrees 2 (by decide)) _))
      (agrees_pow (epD_agrees 3 (by decide)) _))
      (agrees_pow (epD_agrees 4 (by decide)) _))
      (agrees_pow (epD_agrees 9 (by decide)) _))
      (agrees_pow (epD_agrees 12 (by decide)) _))
      (agrees_pow (epD_agrees 18 (by decide)) _))
      (agrees_pow (epD_agrees 36 (by decide)) _))

private theorem vec_rep9 (i : Fin 4) : Rep (vec9 i) (finite9 i) := by
  unfold vec9 finite9
  exact (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
      (seed96_rep _)))))))))

private theorem ps_map9 (i : Fin 4) :
    PowerSeries.map (Int.castRingHom ℂ) (ps9 ℤ i) = ps9 ℂ i := by
  simp [ps9, epD, ep, PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem vec_repC9 (i : Fin 4) : RepC (vec9 i) (ps9 ℂ i) := by
  intro n hn
  have h := vec_rep9 i n hn
  have h' : RNotes.PartI.Chapter15.Entry1591Series.read (vec9 i) n =
      (finite9 i).coeff n := by
    unfold RNotes.PartI.Chapter15.Entry1591Series.read
    rw [h] <;> rfl
  rw [← ps_map9, PowerSeries.coeff_map, agrees9 i n hn, h'] <;> rfl

private def data9 (i : Fin 4) : List ℤ :=
  ![[0,0,0,0,1,0,-4,-2,1,8,11,-2,-4,-24,-9,16,-16,16,0,22,35,-40,34,-40,8,104,-81,-96,-124,-8,120,2,116,8,-123,204,108,-88,-9,128,176,-288,-272,-214,-410,216,380,-124,-496,-56,765,192,602,656,-324,4,-184,-136,-833,-502,552,-280,-747,-272,-384,-144,1248,842,249,-512,-512,352,648,720,684,-480,-928,-88,40,450,428,-144,257,362,-1568,-96,-2043,-592,544,-1136,-1296,-1612,860,1320,4768,996,416],
    [0,0,0,0,0,1,-1,-5,2,8,9,-3,-22,-6,-12,16,36,-14,27,1,10,-40,-126,60,20,44,72,-96,-36,3,138,113,-152,8,99,-250,-54,-4,-84,128,108,214,-392,-265,452,216,180,262,8,-464,-240,192,-324,-409,-81,-98,-272,-136,765,387,444,704,444,-272,-432,-262,-444,755,-594,-512,-1224,-848,756,504,336,-480,-36,636,1954,-279,280,-144,-585,511,-848,-402,-204,-592,1368,1420,-1134,-358,520,1320,-1512,-1162,-2992],
    [0,0,0,0,1,-2,-2,2,3,10,-7,-8,-14,-12,33,2,20,-4,0,14,-63,-14,-38,32,76,40,-63,-66,56,82,60,-74,-36,-134,3,56,-54,-56,177,196,-148,-140,-136,34,258,378,20,-384,-296,272,-285,132,62,-350,-162,68,408,-242,877,176,204,-656,-141,-610,-816,956,624,58,-237,152,-1304,1136,972,144,-1356,-600,116,272,20,486,-1020,-828,1751,-1080,-304,204,2451,358,2776,-1720,-648,-836,-780,678,-3224,-784,-1808],
    [0,0,0,0,0,1,-1,-3,0,2,9,1,-4,-6,-18,10,0,2,9,3,36,-22,-18,-4,-16,36,18,-42,-72,-29,66,63,0,50,-9,-34,36,-12,-90,20,144,22,-176,-171,-72,18,180,174,-64,-264,270,84,72,199,-81,-54,-288,-10,-315,-97,264,360,-54,22,0,-454,60,513,-36,-392,-144,-544,144,360,792,-120,-360,92,658,-105,576,180,-693,651,-704,-234,-1566,-514,-288,668,-594,-378,720,654,2160,206,-256]] i

-- The lists are only certificates; the equalities below check their
-- generation from finite Euler products in the kernel.
set_option maxHeartbeats 0 in
private theorem vec_eq9 (i : Fin 4) : vec9 i = data9 i := by
  fin_cases i <;> decide +kernel

private theorem data_zero9 :
    ∀ n : Fin 37,
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 0) n.val +
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 1) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 2) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 3) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 3) n.val -
      RNotes.PartI.Chapter15.Entry1591Series.read (data9 3) n.val = 0 := by
  decide +kernel

private theorem small_coeff9 (n : ℕ) (hn : n ≤ 36) :
    (ps9 ℂ 0 + ps9 ℂ 1 - ps9 ℂ 2 - ps9 ℂ 3 - ps9 ℂ 3 -
      ps9 ℂ 3).coeff n = 0 := by
  have hn' : n ≤ cutoff := by unfold cutoff; omega
  have h := data_zero9 ⟨n, by omega⟩
  have h0 := vec_repC9 0 n hn'
  have h1 := vec_repC9 1 n hn'
  have h2 := vec_repC9 2 n hn'
  have h3 := vec_repC9 3 n hn'
  rw [vec_eq9 0] at h0
  rw [vec_eq9 1] at h1
  rw [vec_eq9 2] at h2
  rw [vec_eq9 3] at h3
  simp only [map_add, map_sub]
  rw [← h0, ← h1, ← h2, ← h3]
  exact_mod_cast h

private def qp9 (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp9 (z : ℂ) : qp9 z = Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) := by
  simp [qp9, Function.Periodic.qParam]

private lemma qp_scale9 (d : ℕ) (z : ℂ) : qp9 ((d:ℂ)*z) = qp9 z^d := by
  rw [qp_exp9, qp_exp9, ← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def phase9 (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*z/12)

private lemma phase24_9 (z : ℂ) : phase9 z^24 = qp9 z := by
  rw [qp_exp9]
  unfold phase9
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale9 (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z) = phase9 z^d * eulerDisk643 (qp9 z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*Complex.I*((d:ℂ)*z)/12) = phase9 z^d := by
    unfold phase9
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z) = qp9 z^d := by
    rw [← qp_scale9]
    simp [EtaProductPhase.q, qp_exp9]
  rw [EtaSTTransform.eta_eq_etaProduct, EtaProductPhase.etaProduct, hp, hq]
  rfl

private lemma eta_one9 (z : ℂ) :
    ModularForm.eta z = phase9 z * eulerDisk643 (qp9 z) := by
  simpa only [Nat.cast_one, one_mul, pow_one] using eta_scale9 1 z

private def disk9 (i : Fin 4) (q : ℂ) : ℂ :=
  q ^ (shift9 i)
    * (eulerDisk643 (q ^ 1)) ^ (exps9 i 1)
    * (eulerDisk643 (q ^ 2)) ^ (exps9 i 2)
    * (eulerDisk643 (q ^ 3)) ^ (exps9 i 3)
    * (eulerDisk643 (q ^ 4)) ^ (exps9 i 4)
    * (eulerDisk643 (q ^ 9)) ^ (exps9 i 9)
    * (eulerDisk643 (q ^ 12)) ^ (exps9 i 12)
    * (eulerDisk643 (q ^ 18)) ^ (exps9 i 18)
    * (eulerDisk643 (q ^ 36)) ^ (exps9 i 36)

private theorem row_value9 (i : Fin 4) (z : ℍ) :
    etaQuotient 36 (expsZ9 i) (z:ℂ) = disk9 i (qp9 (z:ℂ)) := by
  -- Keep the exponents symbolic while expanding the divisor product.
  have hz6 : exps9 i 6 = 0 := by simp [exps9]
  have hrow : etaQuotient 36 (expsZ9 i) (z:ℂ) =
      ModularForm.eta (z:ℂ)^(exps9 i 1) *
      ModularForm.eta (2*(z:ℂ))^(exps9 i 2) *
      ModularForm.eta (3*(z:ℂ))^(exps9 i 3) *
      ModularForm.eta (4*(z:ℂ))^(exps9 i 4) *
      ModularForm.eta (9*(z:ℂ))^(exps9 i 9) *
      ModularForm.eta (12*(z:ℂ))^(exps9 i 12) *
      ModularForm.eta (18*(z:ℂ))^(exps9 i 18) *
      ModularForm.eta (36*(z:ℂ))^(exps9 i 36) := by
    rw [etaQuotient, div36]
    norm_num [Finset.prod_insert, expsZ9, _root_.zpow_natCast, hz6] <;> ring
  -- Specialize the casted natural argument before rewriting the eta factors.
  have h2 := eta_scale9 2 (z:ℂ)
  have h3 := eta_scale9 3 (z:ℂ)
  have h4 := eta_scale9 4 (z:ℂ)
  have h9 := eta_scale9 9 (z:ℂ)
  have h12 := eta_scale9 12 (z:ℂ)
  have h18 := eta_scale9 18 (z:ℂ)
  have h36 := eta_scale9 36 (z:ℂ)
  simp only [Nat.cast_ofNat] at h2 h3 h4 h9 h12 h18 h36
  rw [hrow, eta_one9 (z:ℂ), h2, h3, h4, h9, h12, h18, h36]
  -- Convert only the leading nome power; leave the Euler arguments alone.
  have hphase : qp9 (z:ℂ) ^ (shift9 i) =
      phase9 (z:ℂ) ^ (24 * shift9 i) := by
    rw [← phase24_9, pow_mul]
  unfold disk9
  rw [hphase]
  fin_cases i <;>
    norm_num [exps9, shift9, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem realizes9 (i : Fin 4) (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes q (ps9 ℂ i) (disk9 i q) := by
  unfold ps9 disk9
  exact (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q (shift9 i))
      (realizes_pow (realizes_epD q hq 1 (by decide)) (exps9 i 1)))
      (realizes_pow (realizes_epD q hq 2 (by decide)) (exps9 i 2)))
      (realizes_pow (realizes_epD q hq 3 (by decide)) (exps9 i 3)))
      (realizes_pow (realizes_epD q hq 4 (by decide)) (exps9 i 4)))
      (realizes_pow (realizes_epD q hq 9 (by decide)) (exps9 i 9)))
      (realizes_pow (realizes_epD q hq 12 (by decide)) (exps9 i 12)))
      (realizes_pow (realizes_epD q hq 18 (by decide)) (exps9 i 18)))
      (realizes_pow (realizes_epD q hq 36 (by decide)) (exps9 i 36)))

private theorem eta_identity9 (z : ℍ) :
    etaQuotient 36 (expsZ9 0) (z:ℂ) + etaQuotient 36 (expsZ9 1) (z:ℂ) -
    etaQuotient 36 (expsZ9 2) (z:ℂ) - etaQuotient 36 (expsZ9 3) (z:ℂ) -
    etaQuotient 36 (expsZ9 3) (z:ℂ) - etaQuotient 36 (expsZ9 3) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 4 =>
    etaQuotientModularCriterion 36 (expsZ9 i) 6 (criterion9 i)
  let G : ModularForm (Gamma0Real 36) 6 :=
    F 0 + F 1 - F 2 - F 3 - F 3 - F 3
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 36)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 36) 6
  have hp := gamma0_one_mem_strictPeriods 36
  have hrow (i : Fin 4) : UpperHalfPlane.qExpansion 1 (F i) = ps9 ℂ i := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := F i)
      (c := fun m => (ps9 ℂ i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hF i t, row_value9]
    have ht : ‖qp9 (t:ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) t.im_pos
    simpa only [Realizes, smul_eq_mul, qp9] using realizes9 i (qp9 (t:ℂ)) ht
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      UpperHalfPlane.qExpansion 1 (F 0) + UpperHalfPlane.qExpansion 1 (F 1) -
      UpperHalfPlane.qExpansion 1 (F 2) - UpperHalfPlane.qExpansion 1 (F 3) -
      UpperHalfPlane.qExpansion 1 (F 3) - UpperHalfPlane.qExpansion 1 (F 3) := by
    change Q (F 0 + F 1 - F 2 - F 3 - F 3 - F 3) =
      Q (F 0) + Q (F 1) - Q (F 2) - Q (F 3) - Q (F 3) - Q (F 3)
    simp only [map_sub, map_add]
  have hz : G = 0 := by
    apply sturm_theorem 36 6 (by decide)
    intro n hn
    rw [bound36] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n = 0
    rw [hGexp, hrow 0, hrow 1, hrow 2, hrow 3]
    exact small_coeff9 n hn
  have h := congrArg (fun g : ModularForm (Gamma0Real 36) 6 => g z) hz
  change F 0 z + F 1 z - F 2 z - F 3 z - F 3 z - F 3 z = 0 at h
  rw [hF 0 z, hF 1 z, hF 2 z, hF 3 z] at h
  exact h

private theorem disk_identity9 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    disk9 0 q + disk9 1 q - disk9 2 q - disk9 3 q -
      disk9 3 q - disk9 3 q = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp9 (z:ℂ) = q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := eta_identity9 z
  rw [row_value9 0 z, row_value9 1 z, row_value9 2 z, row_value9 3 z, hz] at h
  exact h

private abbrev E9 (q : ℝ) : ℝ := qPochR q q

private theorem euler_real9 {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x:ℂ) = (E9 x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 RNotes.qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [RNotes.qPochhammerFactor, pow_succ, mul_comm]

private def real9 (i : Fin 4) (q : ℝ) : ℝ :=
  q ^ (shift9 i)
    * (E9 (q ^ 1)) ^ (exps9 i 1)
    * (E9 (q ^ 2)) ^ (exps9 i 2)
    * (E9 (q ^ 3)) ^ (exps9 i 3)
    * (E9 (q ^ 4)) ^ (exps9 i 4)
    * (E9 (q ^ 9)) ^ (exps9 i 9)
    * (E9 (q ^ 12)) ^ (exps9 i 12)
    * (E9 (q ^ 18)) ^ (exps9 i 18)
    * (E9 (q ^ 36)) ^ (exps9 i 36)

private theorem disk_real9 (i : Fin 4) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    disk9 i (q:ℂ) = (real9 i q : ℂ) := by
  have hd (d : ℕ) (hd : d ≠ 0) :
      eulerDisk643 ((q:ℂ)^d) = (E9 (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real9 (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  simp only [disk9, real9, Complex.ofReal_mul, Complex.ofReal_pow,
    hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide), hd 9 (by decide), hd 12 (by decide), hd 18 (by decide), hd 36 (by decide)]

private theorem real_identity9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    real9 0 q + real9 1 q - real9 2 q - real9 3 q -
      real9 3 q - real9 3 q = 0 := by
  have hq : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h := disk_identity9 (q:ℂ) hq hq0
  rw [disk_real9 0 q h0 h1, disk_real9 1 q h0 h1,
    disk_real9 2 q h0 h1, disk_real9 3 q h0 h1] at h
  exact_mod_cast h

private lemma realPoch_eq9 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma Epos9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E9 q := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  change 0 < qPochR q q
  rw [← realPoch_eq9 q q hq]
  exact realQPoch_pos q q hq hq

private lemma Epow_pos9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : 0 < E9 (q^d) :=
  Epos9 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hd)

private def T19 (q : ℝ) : ℝ :=
  E9 (q^2)^2 * E9 (q^9) / (q * E9 q * E9 (q^18)^2)

private def T29 (q : ℝ) : ℝ :=
  E9 (q^2)^2 * E9 (q^36) / (E9 (q^4) * E9 (q^18)^2)

private def T39 (q : ℝ) : ℝ :=
  E9 q * E9 (q^4) * E9 (q^18) /
    (q * E9 (q^2) * E9 (q^9) * E9 (q^36))

private theorem quotient_identity9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    T19 q + T29 q - T39 q = 3 := by
  have hA := Epos9 q h0 h1
  have hB := Epow_pos9 q h0 h1 2 (by decide)
  have hD := Epow_pos9 q h0 h1 4 (by decide)
  have hC := Epow_pos9 q h0 h1 9 (by decide)
  have hJ := Epow_pos9 q h0 h1 18 (by decide)
  have hF := Epow_pos9 q h0 h1 36 (by decide)
  have h3 := Epow_pos9 q h0 h1 3 (by decide)
  have h12 := Epow_pos9 q h0 h1 12 (by decide)
  have hH : 0 < real9 3 q := by
    norm_num [real9, exps9, shift9, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    positivity
  have ht1 : T19 q * real9 3 q = real9 0 q := by
    norm_num [T19, real9, exps9, shift9, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', hB.ne', hD.ne', hC.ne', hJ.ne', hF.ne'] <;> ring
  have ht2 : T29 q * real9 3 q = real9 1 q := by
    norm_num [T29, real9, exps9, shift9, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', hB.ne', hD.ne', hC.ne', hJ.ne', hF.ne'] <;> ring
  have ht3 : T39 q * real9 3 q = real9 2 q := by
    norm_num [T39, real9, exps9, shift9, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h0.ne', hA.ne', hB.ne', hD.ne', hC.ne', hJ.ne', hF.ne'] <;> ring
  apply mul_right_cancel₀ hH.ne'
  rw [sub_mul, add_mul, ht1, ht2, ht3]
  linarith only [real_identity9 q h0 h1]

/-! Recover the three theta constants, without squaring the multiplier
identity or choosing a possibly wrong sign. -/

private lemma theta_products9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2*q^((1:ℝ)/4)*(E9 (q^4))^2/E9 (q^2) ∧
    thetaThree q = (E9 (q^2))^5/((E9 q)^2*(E9 (q^4))^2) ∧
    thetaFour q = (E9 q)^2/E9 (q^2) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hE1 := (Epos9 q h0 h1).ne'
  have hE2 := (Epow_pos9 q h0 h1 2 (by decide)).ne'
  have hE4 := (Epow_pos9 q h0 h1 4 (by decide)).ne'
  have hodd := qPochR_self_even_odd q hq
  change E9 q = qPochR q (q^2)*E9 (q^2) at hodd
  have hv : qPochR q (q^2) = E9 q/E9 (q^2) :=
    (eq_div_iff hE2).2 hodd.symm
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  change E9 (-q) = qPochR (-q) (q^2)*E9 (q^2) at hn
  have hw0 := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2 = q^4 by ring] at hw0
  have hw1 : E9 (q^4) = qPochR (-(q^2)) (q^2)*E9 (q^2) := hw0.symm
  have hw : qPochR (-(q^2)) (q^2) = E9 (q^4)/E9 (q^2) :=
    (eq_div_iff hE2).2 hw1.symm
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change E9 (-q)*E9 q*E9 (q^4) = E9 (q^2)^3 at hthree
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2) = E9 (q^2)^2/(E9 q*E9 (q^4)) := by
    apply (eq_div_iff (mul_ne_zero hE1 hE4)).2
    apply mul_right_cancel₀ hE2
    linear_combination hthree
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq9 _ _ hq2]
    rw [hw]
    field_simp [hE2] <;> ring
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq9 _ _ hq2]
    rw [hu]
    field_simp [hE1, hE4] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq9 _ _ hq2]
    rw [hv]
    field_simp [hE2] <;> ring

private lemma same_sq9 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private theorem theta_identity9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let u := thetaTwo q / thetaTwo (q^9)
    let v := thetaFour q / thetaFour (q^9)
    let w := thetaThree q / thetaThree (q^9)
    3/w = Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2) := by
  let u := thetaTwo q / thetaTwo (q^9)
  let v := thetaFour q / thetaFour (q^9)
  let w := thetaThree q / thetaThree (q^9)
  change 3/w = Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2)
  have hr0 : 0 < q^9 := pow_pos h0 _
  have hr1 : q^9 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨ht2, ht3, ht4⟩ := theta_constants_pos q h0 h1
  obtain ⟨hr2, hr3, hr4⟩ := theta_constants_pos (q^9) hr0 hr1
  have hu : 0 < u := div_pos ht2 hr2
  have hv : 0 < v := div_pos ht4 hr4
  have hw : 0 < w := div_pos ht3 hr3
  have hA := Epos9 q h0 h1
  have hB := Epow_pos9 q h0 h1 2 (by decide)
  have hD := Epow_pos9 q h0 h1 4 (by decide)
  have hC := Epow_pos9 q h0 h1 9 (by decide)
  have hJ := Epow_pos9 q h0 h1 18 (by decide)
  have hF := Epow_pos9 q h0 h1 36 (by decide)
  have hroot := Real.rpow_pos_of_pos h0 ((1:ℝ)/4)
  have hpower : (q^9)^((1:ℝ)/4) = q^2*q^((1:ℝ)/4) := by
    rw [← Real.rpow_natCast_mul h0.le 9 ((1:ℝ)/4)]
    rw [show ((9:ℕ):ℝ)*((1:ℝ)/4) = ((2:ℕ):ℝ)+((1:ℝ)/4) by norm_num,
      Real.rpow_add h0, Real.rpow_natCast]
  obtain ⟨h2, h3, h4⟩ := theta_products9 q h0 h1
  obtain ⟨h2', h3', h4'⟩ := theta_products9 (q^9) hr0 hr1
  rw [hpower, show (q^9)^4 = q^36 by ring, show (q^9)^2 = q^18 by ring] at h2'
  rw [show (q^9)^4 = q^36 by ring, show (q^9)^2 = q^18 by ring] at h3'
  rw [show (q^9)^2 = q^18 by ring] at h4'
  have hp1 : 0 < T19 q := by unfold T19; positivity
  have hp2 : 0 < T29 q := by unfold T29; positivity
  have hp3 : 0 < T39 q := by unfold T39; positivity
  have huw : u*w = (T19 q)^2 := by
    dsimp only [u, w, T19]
    rw [h2, h2', h3, h3']
    field_simp [h0.ne', hroot.ne', hA.ne', hB.ne', hD.ne', hC.ne',
      hJ.ne', hF.ne'] <;> ring
  have hvw : v*w = (T29 q)^2 := by
    dsimp only [v, w, T29]
    rw [h4, h4', h3, h3']
    field_simp [hA.ne', hB.ne', hD.ne', hC.ne', hJ.ne', hF.ne'] <;> ring
  have huv : u*v = (T39 q)^2 := by
    dsimp only [u, v, T39]
    rw [h2, h2', h4, h4']
    field_simp [h0.ne', hroot.ne', hA.ne', hB.ne', hD.ne', hC.ne',
      hJ.ne', hF.ne'] <;> ring
  have hs1 : Real.sqrt (u/w)*w = T19 q := by
    apply same_sq9 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp1.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg hu.le hw.le)]
    calc
      u/w*w^2 = u*w := by field_simp [hw.ne'] <;> ring
      _ = (T19 q)^2 := huw
  have hs2 : Real.sqrt (v/w)*w = T29 q := by
    apply same_sq9 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp2.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv.le hw.le)]
    calc
      v/w*w^2 = v*w := by field_simp [hw.ne'] <;> ring
      _ = (T29 q)^2 := hvw
  have hs3 : Real.sqrt (u*v/w^2)*w = T39 q := by
    apply same_sq9 _ _ (mul_nonneg (Real.sqrt_nonneg _) hw.le) hp3.le
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hu.le hv.le) (sq_nonneg w))]
    calc
      u*v/w^2*w^2 = u*v := by field_simp [hw.ne'] <;> ring
      _ = (T39 q)^2 := huv
  apply mul_right_cancel₀ hw.ne'
  calc
    (3/w)*w = 3 := by field_simp [hw.ne']
    _ = T19 q + T29 q - T39 q := (quotient_identity9 q h0 h1).symm
    _ = (Real.sqrt (u/w) + Real.sqrt (v/w) - Real.sqrt (u*v/w^2))*w := by
      rw [sub_mul, add_mul, hs1, hs2, hs3]

private lemma K_bridge9 (a : ℝ) (ha : 0 ≤ a) :
    ch17K a = completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome9 (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*(ch17K (1-a)/ch17K a))

private lemma uniform9 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome9 a ∧ nome9 a < 1 ∧
    Real.sqrt a = thetaModulus (nome9 a) ∧
    Real.sqrt (1-a) = thetaComplement (nome9 a) ∧
    ch17K a = Real.pi/2*thetaThree (nome9 a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a) = nome9 a := by
    unfold ellipticNome ratioNome nome9
    rw [hc, ← K_bridge9 (1-a) (sub_nonneg.mpr ha1.le), ← K_bridge9 a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0, hq1, hk, hkc, hK⟩ := h
  exact ⟨hq0, hq1, hk, hc.symm.trans hkc, (K_bridge9 a ha0.le).trans hK⟩

private lemma fourth9 (x y z : ℝ) (hx : 0 ≤ x)
    (h : Real.sqrt x = y^2/z^2) : x = (y/z)^4 := by
  calc
    x = (Real.sqrt x)^2 := (Real.sq_sqrt hx).symm
    _ = (y/z)^4 := by rw [h, ← div_pow]; ring

private lemma root8_of_fourth9 (x t : ℝ) (ht : 0 ≤ t) (h : x = t^4) :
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

theorem finish (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 9 a b) :
    3 / Real.sqrt (ch17K a / ch17K b) =
      Real.rpow (a/b) (1/8:ℝ) + Real.rpow ((1-a)/(1-b)) (1/8:ℝ) -
        Real.rpow (a*(1-a)/(b*(1-b))) (1/8:ℝ) := by
  let q := nome9 a
  let r := nome9 b
  have hratio : ch17K (1-b)/ch17K b = 9*(ch17K (1-a)/ch17K a) := by
    change (9:ℝ)*ch17K (1-a)/ch17K a = ch17K (1-b)/ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r = q^9 := by
    dsimp only [r, q, nome9]
    rw [hratio, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0, hq1, hsa, hsca, hKa⟩ := uniform9 a ha0 ha1
  obtain ⟨hr0, hr1, hsb, hscb, hKb⟩ := uniform9 b hb0 hb1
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
    fourth9 _ _ _ ha0.le hsa
  have hac4 : 1-a = (thetaFour q/thetaThree q)^4 :=
    fourth9 _ _ _ (sub_nonneg.mpr ha1.le) hsca
  have hb4 : b = (thetaTwo r/thetaThree r)^4 :=
    fourth9 _ _ _ hb0.le hsb
  have hbc4 : 1-b = (thetaFour r/thetaThree r)^4 :=
    fourth9 _ _ _ (sub_nonneg.mpr hb1.le) hscb
  have hm : ch17K a/ch17K b = w^2 := by
    rw [hKa, hKb]
    dsimp only [w]
    field_simp [Real.pi_ne_zero, hr3.ne'] <;> ring
  have hsm : Real.sqrt (ch17K a/ch17K b) = w := by
    rw [hm, Real.sqrt_sq hw.le]
  have hR1 : Real.rpow (a/b) (1/8:ℝ) = Real.sqrt (u/w) := by
    apply root8_of_fourth9 _ _ (div_nonneg hu.le hw.le)
    calc
      a/b = (thetaTwo q/thetaThree q)^4/(thetaTwo r/thetaThree r)^4 := by
        rw [ha4, hb4]
      _ = (u/w)^4 := by
        dsimp only [u, w]
        field_simp [hq3.ne', hr2.ne', hr3.ne'] <;> ring
  have hR2 : Real.rpow ((1-a)/(1-b)) (1/8:ℝ) = Real.sqrt (v/w) := by
    apply root8_of_fourth9 _ _ (div_nonneg hv.le hw.le)
    calc
      (1-a)/(1-b) = (thetaFour q/thetaThree q)^4/(thetaFour r/thetaThree r)^4 := by
        rw [hac4, hbc4]
      _ = (v/w)^4 := by
        dsimp only [v, w]
        field_simp [hq3.ne', hr4.ne', hr3.ne'] <;> ring
  have hR3 : Real.rpow (a*(1-a)/(b*(1-b))) (1/8:ℝ) =
      Real.sqrt (u*v/w^2) := by
    apply root8_of_fourth9 _ _ (div_nonneg (mul_nonneg hu.le hv.le) (sq_nonneg w))
    calc
      a*(1-a)/(b*(1-b)) =
          ((thetaTwo q/thetaThree q)^4*(thetaFour q/thetaThree q)^4) /
          ((thetaTwo r/thetaThree r)^4*(thetaFour r/thetaThree r)^4) := by
        rw [hac4, hbc4, ha4, hb4]
      _ = (u*v/w^2)^4 := by
        dsimp only [u, v, w]
        field_simp [hq3.ne', hr2.ne', hr3.ne', hr4.ne'] <;> ring
  rw [hsm, hR1, hR2, hR3]
  dsimp only [u, v, w]
  rw [hn]
  exact theta_identity9 q hq0 hq1

end
end E17324b

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 9 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (3 / (Real.sqrt m)) = (((Real.rpow (a / b) (1 / 8 : ℝ)) + (Real.rpow ((1 - a) / (1 - b)) (1 / 8 : ℝ))) - (Real.rpow ((a * (1 - a)) / (b * (1 - b))) (1 / 8 : ℝ))) := by
  exact E17324b.finish a b ha0 ha1 hb0 hb1 hdegree