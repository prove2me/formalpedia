-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Facts.hasCentralChar_comp_thetaW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:28:08.224191+00:00
-- url     : https://prove2.me/submissions/4e5d5b41-d0e3-49af-b802-b041f944a4a6

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
namespace GlobalTheory.CompanionTheory.StdQuot
section Theta
variable {k : Type} [Field k] {N : ℕ}
private theorem portHelper8cf47b011b7f (g : GL (Fin N) k) (i j : Fin N) :
    (thetaW k N g).val i j = (g⁻¹).val (Fin.rev j) (Fin.rev i) := by
  simp [thetaW, invT, Matrix.reindexAlgEquiv_apply]
end Theta
end GlobalTheory.CompanionTheory.StdQuot
end
end


section
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
namespace PositivityTheory.RgUd.Exp.Facts
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem portHelper7a7f5d4bd701 (N : ℕ) (z : kˣ) :
    Zc.Cos.thetaW k N (GeneralLinearGroup.scalar (Fin N) z) = GeneralLinearGroup.scalar (Fin N) z⁻¹ := by
  ext i j
  rw [GlobalTheory.CompanionTheory.StdQuot.portHelper8cf47b011b7f, ← map_inv]
  simp [GeneralLinearGroup.scalar]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply, hij, Ne.symm hij]
end PositivityTheory.RgUd.Exp.Facts
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Facts
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (ω : kˣ →* ℂˣ) (h : HasCentralChar π ω) :
    HasCentralChar (π.comp (Zc.Cos.thetaW k N)) ω⁻¹ := by
  intro z v
  rw [MonoidHom.comp_apply, PositivityTheory.RgUd.Exp.Facts.portHelper7a7f5d4bd701, h z⁻¹ v, MonoidHom.inv_apply, map_inv]
