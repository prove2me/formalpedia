-- Prove2me | solution 1 for GlobalTheory.TamUnf.exists_SUAdelic_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:30.358412+00:00
-- url     : https://prove2.me/submissions/a80e90b5-5a3b-4f74-9fde-8ceabba0ce2b

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplittingStatement
import Definitions.hex_1c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCmTypeHomeomorphStatement
import Definitions.hex_20.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIsoStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealization
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_60.hex_3d.Thm_GlobalTheory_T_archimedean_cm_type_homeomorph
import Theorems.hex_7a.hex_69.Thm_GlobalTheory_T_archimedean_special_unitary_iso
import Theorems.hex_b1.hex_1b.Thm_GlobalTheory_T_special_unitary_adelic_splitting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.TamUnf
namespace GlobalTheory.TamUnf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)),
    (∀ a b, IsCMField.complexConj E (G a b) = G b a) → G.det ≠ 0 →
    (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
    ∃ e : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ ≃ₜ* realSU Ψ G × finSU (IsCMField.complexConj E).toAlgHom Gᵀ,
      ∀ h, (∀ ρ, (((e h).1 : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
          infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1) ∧
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ (e h).2.1 :
          GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
          Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) =
          finMat (IsCMField.complexConj E).toAlgHom Gᵀ h.1 := by
  intro E _ _ _ r G Ψ θ hG hdet hΨ hθ
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.archimedean_cm_type_homeomorph E Ψ θ hΨ hθ
  obtain ⟨f, hf⟩ := GlobalTheory.T.archimedean_special_unitary_iso E r G Ψ θ hθ Φ hΦ
  obtain ⟨e, he⟩ := GlobalTheory.T.special_unitary_adelic_splitting (maximalRealSubfield E) E (IsCMField.complexConj E).toAlgHom r Gᵀ
  let p : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ ≃ₜ* realSU Ψ G × finSU (IsCMField.complexConj E).toAlgHom Gᵀ :=
    { e.toMulEquiv.trans (f.toMulEquiv.prodCongr (MulEquiv.refl _)) with
      continuous_toFun := ((f.continuous.comp continuous_fst).prodMk continuous_snd).comp e.continuous
      continuous_invFun := e.symm.continuous.comp ((f.symm.continuous.comp continuous_fst).prodMk continuous_snd) }
  refine ⟨p, fun h => ⟨fun ρ => ?_, (he h).2⟩⟩
  show (((f (e h).1 : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ)) = _
  rw [hf, (he h).1]
  rfl
end GlobalTheory.TamUnf
