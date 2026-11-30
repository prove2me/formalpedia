-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.Supp.supp_le_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:24.967479+00:00
-- url     : https://prove2.me/submissions/4f771ad7-d339-401c-9aeb-7ce335086961

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
import Theorems.hex_d8.hex_ab.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_idem_self
import Theorems.hex_4e.hex_37.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_idem_orth
import Theorems.hex_33.hex_82.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_idem_eq_add
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_supp_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SaGen.Supp
theorem _root_.solution [DecidableEq (InfinitePlace F)] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (N : Subgroup (HA (AF F) σ J))
    {A₁ B₁ : Finset (InfinitePlace F)} {A₂ B₂ : Finset (HeightOneSpectrum (𝓞 F))} {a b δ : AF F}
    (ha : IsPlacesIdem A₁ A₂ a) (hb : IsPlacesIdem B₁ B₂ b) (h₁ : Disjoint A₁ B₁) (h₂ : Disjoint A₂ B₂)
    (hδ : IsPlacesIdem (A₁ ∪ B₁) (A₂ ∪ B₂) δ) (hNa : SUSupp σ J a ⊆ N) (hNb : SUSupp σ J b ⊆ N) :
    SUSupp σ J δ ⊆ N := by
  intro g hg
  rw [idem_eq_add ha hb h₁ h₂ hδ] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := supp_split σ J (idem_self ha) (idem_self hb) (idem_orth ha hb h₁ h₂) hg
  exact N.mul_mem (hNa hx) (hNb hy)
end GlobalTheory.CompanionTheory.SaGen.Supp
