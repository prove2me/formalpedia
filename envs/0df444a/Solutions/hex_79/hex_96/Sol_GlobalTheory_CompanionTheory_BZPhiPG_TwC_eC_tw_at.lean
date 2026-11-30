-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.TwC.eC_tw_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:17.869987+00:00
-- url     : https://prove2.me/submissions/daa9d41c-2f83-4028-a0d8-95bc56c37fbf

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_keyD_last
import Theorems.hex_a6.hex_b8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_key
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_qC_intC_tw
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.TwC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.TwC
theorem _root_.solution {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
    (u : MirUin k ((i + 1) + t + 1)) (f : XS τ σ) (m : Mir k ((i + 1) + t))
    (v : Multiplicative (Fin ((i + 1) + t + 1) → k))
    (hv : unip k ((i + 1) + t + 1) v = ((u : Mir k ((i + 1) + t + 1)) : GL (Fin ((i + 1) + t + 2)) k)) :
    eC ψ (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) (u : Mir k ((i + 1) + t + 1)) f) m =
      ((mirChar k ψ ((i + 1) + t) u : ℂˣ) : ℂ) • eC ψ f m := by
  have hu : (u : Mir k ((i + 1) + t + 1)) = uG (i + 1) (t + 1) v.toAdd := Subtype.ext hv.symm
  have hθ : ((mirChar k ψ ((i + 1) + t) u : ℂˣ) : ℂ) =
      ((Circle.toUnits (ψ (keyD m v.toAdd (Fin.last t))) : ℂˣ) : ℂ) := by
    rw [mirChar_eq k ψ _ u v hv.symm, keyD_last]
    rfl
  have h := qC_intC_tw τ σ ψ hψ f (sEmb k _ m) (u : Mir k ((i + 1) + t + 1)) (keyC m v.toAdd) (keyD m v.toAdd)
    (fun d => by rw [hu]; exact key m v.toAdd d)
  show ((dpowM ((i + 1) + t) (-1 / 2) m : ℂˣ) : ℂ) • qC τ σ (intC ψ _ (sEmb k _ m)) =
    ((mirChar k ψ ((i + 1) + t) u : ℂˣ) : ℂ) • ((dpowM ((i + 1) + t) (-1 / 2) m : ℂˣ) : ℂ) • qC τ σ (intC ψ f (sEmb k _ m))
  rw [h, hθ, smul_comm]
end GlobalTheory.CompanionTheory.BZPhiPG.TwC
