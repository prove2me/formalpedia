-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.JB.je_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:59:05.488433+00:00
-- url     : https://prove2.me/submissions/7970009e-9bbe-4673-9fcc-622b91133e28

import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Definitions.hex_e3.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_RunFinOf
import Definitions.hex_1e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_12.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PJEigB
import Theorems.hex_d7.hex_0c.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_fixed_eqv
import Theorems.hex_83.hex_5f.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_hkG_eqv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_71.hex_f5.Thm_PositivityTheory_Rg_BcB_F_Tail_pair_double_coset_finite_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.JB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Tail.JB
theorem _root_.solution (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLw a w × GLw b w) V}
    {σ : Representation ℂ (GLw a w × GLw b w) W} (φ : ρ.Equiv σ) (ξa : Fin a → ℂˣ) (ξb : Fin b → ℂˣ) :
    JE w ϖ ρ ξa ξb → JE w ϖ σ ξa ξb := by
  rintro ⟨v, hv, hne, hev⟩
  refine ⟨φ.toLinearEquiv v, fixed_eqv φ _ v hv, fun h0 => hne (φ.toLinearEquiv.map_eq_zero_iff.1 h0),
    fun x y hx hy => ?_⟩
  rw [← hkG_eqv φ _ _ (pair_double_coset_finite_support w ϖ x y), hev x y hx hy, map_smul]
end PositivityTheory.Rg.BcB.F.Tail.JB
