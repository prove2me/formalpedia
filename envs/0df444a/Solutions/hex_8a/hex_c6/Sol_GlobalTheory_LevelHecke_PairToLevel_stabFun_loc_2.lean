-- Prove2me | solution 2 for GlobalTheory.LevelHecke.PairToLevel.stabFun_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:28.403607+00:00
-- url     : https://prove2.me/submissions/235f981c-6476-47cc-8290-92b6d1b64a3a

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
import Theorems.hex_33.hex_b0.Thm_GlobalTheory_LevelHecke_PairToLevel_stabFun_gen
import Theorems.hex_a1.hex_37.Thm_GlobalTheory_LevelHecke_PairToLevel_exists_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_locV
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.LevelHecke.PairToLevel
theorem _root_.solution {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) {L1 L2 : Submodule (𝓞 E) (Fin n → E)}
    {M : Type} [AddCommGroup M] [Module (intV E v) M]
    (Λ : Submodule (intV E v) (Fin n → E ⊗[F] v.adicCompletion F)) (f : Λ →ₗ[intV E v] M)
    (y1 y2 : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hy1 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L1 ↔ (y1⁻¹).1 *ᵥ x ∈ Λ)
    (hy2 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 ↔ (y2⁻¹).1 *ᵥ x ∈ Λ)
    (g : GL (Fin n) E) (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime]
    (hN : ∀ a : 𝓞 E, a ∉ P → a ∉ Q → ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ b : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) r = b * a)
    (hP : Formalism.HermitianLatticesTheory.localization₂ P (mulLat g.1 L2) = Formalism.HermitianLatticesTheory.localization₂ P L1)
    (hQ : Formalism.HermitianLatticesTheory.localization₂ Q (mulLat g.1 L2) = Formalism.HermitianLatticesTheory.localization₂ Q L1)
    (hf : ∀ w ∈ L2, g.1 *ᵥ w ∈ L1 → ∀ h1 h2,
      f ⟨(y1⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((g.1 *ᵥ w) a)), h1⟩ =
      f ⟨(y2⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (w a)), h2⟩) :
    y1⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) g * y2 ∈ stabFun Λ f := by
  refine stabFun_gen v Λ f y1 y2 hy1 hy2 g (rlv_locV v P Q hN hP.le hQ.le) (rlv_locV v P Q hN hP.ge hQ.ge) ?_
  intro z hz
  obtain ⟨r, hr, m1⟩ := exists_mul v P Q hN g.1 L2 L1 hP.le hQ.le z hz
  have m2 : algebraMap (𝓞 F) (𝓞 E) r • z ∈ L2 := Submodule.smul_mem _ _ hz
  have n1 := (hy1 _).1 (Submodule.subset_span ⟨_, m1, rfl⟩)
  have n2 := (hy2 _).1 (Submodule.subset_span ⟨_, m2, rfl⟩)
  exact ⟨r, hr, n1, n2, hf _ m2 m1 n1 n2⟩
end GlobalTheory.LevelHecke.PairToLevel
