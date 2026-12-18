-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.ext_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:53.350668+00:00
-- url     : https://prove2.me/submissions/ac281f58-cac9-43ef-aa00-d8db77030567

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_d2.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_Hilbert90NormOneUnitsOfUnrOfNotSplit
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_90.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitoneStatement
import Definitions.hex_dc.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactsStatement
import Definitions.hex_fb.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriOrbitalSupportStatement
import Definitions.hex_0a.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLEqNegLog
import Theorems.hex_8f.hex_8a.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_root_pair
import Theorems.hex_36.hex_eb.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_nv_strictAnti
import Theorems.hex_7d.hex_ee.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_nv_rev
import Theorems.hex_fd.hex_0f.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_diagT_mem_iwGL__24f3206a557e
import Theorems.hex_e9.hex_2a.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_ex_tw
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.CuspRep
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (ϖ : (w.adicCompletion E)ˣ) (hϖ : IsUnifAt ϖ) (a : ℕ)
    (y : Fin a → ℤ) (hy : StrictAnti y) (Q : (w.adicCompletion E)[X]) (hm : Q.Monic) (hQ : IsCsr w Q)
    (hv : HasVals Q (nv y)) :
    ∃ δ : GLw a w, dcos a w (tdiag ϖ y) δ ≠ 0 ∧ (nrmL a w δ).val.charpoly = Q := by
  obtain ⟨u, hQu, hu⟩ := hv
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).1
  have huv : ∀ i, ordL (u i) = nv y i := fun i => (hu i).2
  have hpair := root_pair hU w hw (nv y) (nv_strictAnti hy).injective (nv_rev y) Q hQ u hQu hu0 huv
  obtain ⟨τ, hτ, hN⟩ := ex_tw hU w hw ϖ hϖ a y u hu0 huv hpair
  refine ⟨tdiag ϖ y * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin a) τ, ?_, ?_⟩
  · unfold dcos
    rw [if_pos ⟨1, one_mem _, _, diagT_mem_iwGL' w a τ hτ, by rw [one_mul]⟩]
    exact one_ne_zero
  · rw [hN, charpoly_diagonal, hQu]
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
