-- Prove2me | solution 1 for GlobalTheory.ProperFinite.finite_coh_of_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:09:12.019479+00:00
-- url     : https://prove2.me/submissions/9967446b-b056-42be-879b-c53a91835754

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_9a.hex_7b.Thm_GlobalTheory_ProperFinite_nonempty_coh_pushforward_equiv
import Theorems.hex_20.hex_8b.Thm_GlobalTheory_ProperFinite_eventually_subsingleton_cohOn
import Theorems.hex_53.hex_d0.Thm_GlobalTheory_ProperFinite_isFiniteQC_pushforward
import Theorems.hex_a3.hex_55.Thm_GlobalTheory_ProperFinite_bijective_unit_app
import Theorems.hex_e8.hex_5f.Thm_GlobalTheory_ProperFinite_finite_coh_of_bijective
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_d2.hex_65.Thm_GlobalTheory_exists_fin_affine_cover
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_isAffineHom_diagonal_of_isSeparated
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_isAffineOpen_finset_biInf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory GlobalTheory.ProperFinite
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ProperFinite
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Sp R) [IsProper f]
    (π : X' ⟶ X) (hP : IsProjOver (π ≫ f)) {U : X.Opens} (hU : (U : Set X).Nonempty) [IsIso (π ∣_ U)]
    (ih : letI := algebraΓOfHom f
      ∀ E : X.Modules, IsFiniteQC E → VanishesSomewhere E → ∀ p, Module.Finite R (coh E p))
    (G : X.Modules) [IsFiniteQC G] : letI := algebraΓOfHom f; ∀ p, Module.Finite R (coh G p) := by
  letI := algebraΓOfHom f
  letI := algebraΓOfHom (π ≫ f)
  obtain ⟨_, L, hL⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hP
  have : IsProper π := .of_comp π f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := isAffineHom_diagonal_of_isSeparated f
  obtain ⟨m, D, hD, hc⟩ := exists_fin_affine_cover (X := X) (V := ⊤) isCompact_univ
  have hD' := isAffineOpen_finset_biInf hD
  let E := (Scheme.Modules.pullback π).obj G
  obtain ⟨u, hu⟩ := hU
  let σ : U.toScheme ⟶ X' := inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  obtain ⟨d, hd, s, hs, -⟩ := hL.exists_affine (σ ⟨u, hu⟩)
  have H : ∀ᶠ n : ℕ in atTop, ∀ I : Finset (Fin m), I.Nonempty → ∀ q, 0 < q →
      Subsingleton (cohOn (twist E (lbPow L n)) (π ⁻¹ᵁ (⨅ i ∈ I, D i)) q) :=
    eventually_all.2 fun I => eventually_all.2 fun hI => eventually_subsingleton_cohOn π hL E (hD' I hI)
  obtain ⟨n, hn⟩ := eventually_atTop.1 H
  have hN := isLB_lbPow hL.isLB (d * (n + 1))
  let t : (lbPow L (d * (n + 1))).Sec := secPow s (n + 1)
  have ht : Out.nonzeroLocus t = Out.nonzeroLocus s := nonzeroLocus_secPow s n.succ_pos
  have := isFiniteQC_twist (F := E) hN
  have := isFiniteQC_pushforward π hL (twist E (lbPow L (d * (n + 1))))
  refine finite_coh_of_bijective R ih ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app G ≫
    (Scheme.Modules.pushforward π).map (secHom E t)) (W := U.ι ''ᵁ (σ ⁻¹ᵁ Out.nonzeroLocus s))
    ⟨u, ⟨u, hu⟩, hs, rfl⟩ (fun V hV ha => ?_) fun p => ?_
  · have h₁ : V ≤ U := hV.trans (U.ι_image_le _)
    have h₂ : π ⁻¹ᵁ V ≤ Out.nonzeroLocus t := fun x hx => by
      obtain ⟨y, hy, e⟩ := hV hx
      have e₁ : (π ∣_ U) ⟨x, h₁ hx⟩ = y := Subtype.ext ((morphismRestrict_base_coe π U _).trans e.symm)
      have e₂ : σ y = x := by
        rw [← e₁]
        exact congrArg (fun q => q (⟨x, h₁ hx⟩ : (π ⁻¹ᵁ U).toScheme)) (IsIso.hom_inv_id_assoc (π ∣_ U) (π ⁻¹ᵁ U).ι)
      rw [ht, ← e₂]
      exact hy
    exact (bijective_secHom_app hN t h₂).comp (bijective_unit_app π h₁ ha G)
  · obtain ⟨e⟩ := nonempty_coh_pushforward_equiv R π (fun _ => rfl) (twist E (lbPow L (d * (n + 1)))) hc hD'
      (hn _ (le_trans n.le_succ (Nat.le_mul_of_pos_left _ hd))) p
    have := hL.finite_coh (f := π ≫ f) (fun _ => rfl) (twist E (lbPow L (d * (n + 1)))) p
    exact Module.Finite.equiv e.symm
end GlobalTheory.ProperFinite
