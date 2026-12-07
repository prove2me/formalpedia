-- Prove2me | solution 1 for GlobalTheory.IsoDualChars.exists_pair_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:20.232652+00:00
-- url     : https://prove2.me/submissions/28c52c95-3e31-4785-b1d2-84e3ceb3311b

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_e6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicDualMiddlePartsSymplecticOrthogonalStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicPartRationalCharactersAdelicMatrices
import Theorems.hex_7b.hex_a9.Thm_P2M_GlobalTheory_IsoDualChars_symplO_smul_left__d43bb0a314d3
import Theorems.hex_92.hex_18.Thm_P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5
import Theorems.hex_36.hex_31.Thm_P2M_GlobalTheory_IsoDualChars_trace_incA__6102d288eafc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_10.hex_3b.Thm_GlobalTheory_RatAnnih_exists_symplO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoDualChars
variable {D : D7}
namespace GlobalTheory.IsoDualChars
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (S T : HSp D)
    (c : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (hc : c ≠ 0) :
    ∃ w : WO S T, ψ (symplO S T (c.map (incA D)) w) ≠ 1 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, c i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (Matrix.ext h)
  obtain ⟨x₀, hx₀⟩ := hψ.1.2.2.2
  set q : D.host.F := Algebra.trace D.host.F D.host.E 1 with hq
  have hq0 : q ≠ 0 := by
    rw [hq, ← map_one (algebraMap D.host.F D.host.E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
    exact_mod_cast (Module.finrank_pos (R := D.host.F) (M := D.host.E)).ne'
  set s : AF D.host.F := x₀ * algebraMap D.host.F (AF D.host.F) q⁻¹
  obtain ⟨γ, -, hγ⟩ := GlobalTheory.RatAnnih.exists_symplO_eq S T (s • c.map (incA D)) i j (c i j)⁻¹
  refine ⟨s • γ, ?_⟩
  have h1 : symplO S T (c.map (incA D)) (s • γ) = x₀ := by
    rw [symplO_smul_right', ← symplO_smul_left', hγ, Matrix.smul_apply, Matrix.map_apply, mul_smul_comm,
      map_smul, ← map_mul, inv_mul_cancel₀ hij, trace_incA', smul_eq_mul, ← hq, mul_assoc, ← map_mul,
      inv_mul_cancel₀ hq0, map_one, mul_one]
  rw [h1]
  exact hx₀
end GlobalTheory.IsoDualChars
