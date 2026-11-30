-- Prove2me | solution 1 for GlobalTheory.SplitScalar.sum_sub_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:46.19288+00:00
-- url     : https://prove2.me/submissions/a3d57c5f-ac13-41cd-b7ce-da904590df4b

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SplitScalar_reps_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SplitScalar
theorem _root_.solution {Λ Λ' : AddSubgroup (WO S T)} {e : AE D} (he : IsSplitIdem D e)
    (hst : ∀ u ∈ Λ, e • u ∈ Λ) (hstc : ∀ u ∈ Λ, cA D e • u ∈ Λ) {R R' : Finset (WO S T)}
    (hR : ∀ u ∈ R, u ∈ Λ' ∧ IsHalf e u) (hRu : ∀ u ∈ Λ', IsHalf e u → ∃! v, v ∈ R ∧ u - v ∈ Λ)
    (hR' : ∀ u ∈ R', u ∈ Λ' ∧ IsHalf (cA D e) u) (hRu' : ∀ u ∈ Λ', IsHalf (cA D e) u → ∃! v, v ∈ R' ∧ u - v ∈ Λ)
    {u v u' v' : WO S T} (hu : u ∈ R) (hv : v ∈ R) (hu' : u' ∈ R') (hv' : v' ∈ R') (hne : (u, u') ≠ (v, v')) :
    u + u' - (v + v') ∉ Λ := by
  intro hmem
  have e1 : u + u' - (v + v') = (u - v) + (u' - v') := by abel
  have a1 := (isHalf_iff _ _).1 (isHalf_sub (hR _ hu).2 (hR _ hv).2)
  have a2 := (isHalf_iff _ _).1 (isHalf_sub (hR' _ hu').2 (hR' _ hv').2)
  have b1 : e • (u' - v') = 0 := by rw [← a2, smul_smul, he.2.1, zero_smul]
  have b2 : cA D e • (u - v) = 0 := by rw [← a1, smul_smul, mul_comm, he.2.1, zero_smul]
  have c1 := hst _ hmem
  have c2 := hstc _ hmem
  rw [e1, smul_add, a1, b1, add_zero] at c1
  rw [e1, smul_add, a2, b2, zero_add] at c2
  exact hne (by rw [reps_eq hR hRu hu hv c1, reps_eq hR' hRu' hu' hv' c2])
end GlobalTheory.SplitScalar
