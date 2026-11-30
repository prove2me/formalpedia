-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeNilp.hecke_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:37:22.804481+00:00
-- url     : https://prove2.me/submissions/9f8f3469-336e-4f6c-9e09-5bc75f6ec973

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Definitions.hex_a1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeft
import Theorems.hex_76.hex_14.Thm_GlobalTheory_CompanionTheory_HeckeNilp_eq_zero_of_forms
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_CompanionTheory_HeckeNilp_isHeckeOp_pow
import Theorems.hex_98.hex_68.Thm_GlobalTheory_CompanionTheory_HeckeNilp_exists_forms_vanish
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeNilp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} (d : Fin 2 → ℕ) (hd : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.HeckeNilp
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ m : ℕ, 1 ≤ m → ∀ (d : Fin 2 → ℕ) (hd : ∑ a, d a = N), 0 < d 0 → 0 < d 1 → ∀ T : Module.End ℂ (fixed π (Zls.Km k N m)), Zls.IsHeckeOp π m (Zls.diagPow k N (Zls.omegaVec N (d 0))) T → ∀ v : fixed π (Zls.Km k N m), (Submodule.Quotient.mk (v : V) : Jacquet π (unipRad k (stdBlocks d hd))) = 0 → ∃ r : ℕ, (T ^ r) v = 0 := by
  intro k _ _ _ _ N V _ _ π hπ m hm d hd _ _ T hT v hv
  have hmem : (v : V) ∈ twKer π (unipRad k (stdBlocks d hd)) 1 :=
    (Submodule.Quotient.mk_eq_zero _).1 hv
  obtain ⟨r, hr⟩ := exists_forms_vanish d hd π m hmem
  refine ⟨r, Subtype.ext ?_⟩
  refine eq_zero_of_forms hπ ((T ^ r) v).2 fun l hl => ?_
  rw [← isHeckeOp_pow hπ hm (d 0) hT r v l hl]
  exact hr r le_rfl l hl
end GlobalTheory.CompanionTheory.HeckeNilp
