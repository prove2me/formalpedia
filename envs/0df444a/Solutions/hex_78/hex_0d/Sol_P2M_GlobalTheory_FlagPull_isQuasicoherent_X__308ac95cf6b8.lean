-- Prove2me | solution 1 for P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:57:50.344278+00:00
-- url     : https://prove2.me/submissions/4ca7c0c1-f383-40cb-a233-17212680c67c

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_DualExact_exists_local_section
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_31.hex_96.Thm_GlobalTheory_QCoh_Qcqs_app_res
import Theorems.hex_e3.hex_7b.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_res
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
import Theorems.hex_10.hex_61.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen_iff
import Theorems.hex_21.hex_12.Thm_GlobalTheory_QCoh_isQuasicoherent_of_forall_exists_affine
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagPull
namespace GlobalTheory.FlagPull
theorem _root_.solution {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {s : ℕ} (h₃ : IsVB S.X₃ s) [S.X₁.IsQuasicoherent] : S.X₂.IsQuasicoherent := by
  have := hS.mono_f
  have := hS.epi_g
  have : S.X₃.IsQuasicoherent := h₃.isQuasicoherent
  have hex (W : X.Opens) (t : Γ(S.X₂, W)) (ht : S.g.app W t = 0) : ∃ u, S.f.app W u = t :=
    (QCoh.exact_app_of_exact_of_mono hS.exact W t).1 ht
  refine QCoh.isQuasicoherent_of_forall_exists_affine _ fun x => ?_
  obtain ⟨U, -, hxU, σ, hσ, hg⟩ :=
    DualExact.exists_local_section S.g h₃ (V := ⊤) (x := x) trivial
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
  have hle : U' ≤ U := hle
  refine ⟨U', hU', hxU', fun a => (QCoh.isLocalizedModule_resBasicOpen_iff _ a).2
    ⟨fun t => ?_, fun t ht => ?_⟩⟩
  · have hD : X.basicOpen a ≤ U' := X.basicOpen_le a
    obtain ⟨n, t₃, ht₃⟩ := QCoh.exists_pow_smul_eq_res S.X₃ hU' a hD rfl (S.g.app _ t)
    obtain ⟨u, hu⟩ := hex _ (t - σ _ (hD.trans hle) (S.g.app _ t)) (by rw [map_sub, hg, sub_self])
    obtain ⟨m, u', hu'⟩ := QCoh.exists_pow_smul_eq_res S.X₁ hU' a hD rfl u
    refine ⟨n + m, a ^ m • σ U' hle t₃ + a ^ n • S.f.app U' u', ?_⟩
    have e₁ : S.X₂.presheaf.map (homOfLE hD).op (σ U' hle t₃) =
        σ _ (hD.trans hle) (S.X₃.presheaf.map (homOfLE hD).op t₃) := (hσ _ _ hle hD t₃).symm
    have e₂ : S.X₂.presheaf.map (homOfLE hD).op (S.f.app U' u') =
        S.f.app _ (S.X₁.presheaf.map (homOfLE hD).op u') := (QCoh.app_res S.f hD u').symm
    have e₃ : t = σ _ (hD.trans hle) (S.g.app _ t) + S.f.app _ u := by rw [hu]; abel
    rw [map_add, S.X₂.map_smul, S.X₂.map_smul, e₁, e₂, ← ht₃, ← hu', map_smul,
      Scheme.Modules.Hom.app_smul, map_pow, map_pow, smul_smul, smul_smul]
    conv_lhs => rw [e₃]
    rw [smul_add, pow_add]
    congr 1
    · rw [mul_comm]
  · have hD : X.basicOpen a ≤ U' := X.basicOpen_le a
    obtain ⟨n, hn⟩ := QCoh.exists_pow_smul_eq_zero S.X₃ hU' a hD rfl (S.g.app U' t)
      (by rw [← QCoh.app_res, ht, map_zero])
    obtain ⟨u, hu⟩ := hex U' (a ^ n • t) (by rw [Scheme.Modules.Hom.app_smul, hn])
    obtain ⟨m, hm⟩ := QCoh.exists_pow_smul_eq_zero S.X₁ hU' a hD rfl u
      (QCoh.injective_app_of_mono S.f _ (by
        rw [QCoh.app_res, hu, S.X₂.map_smul, ht, smul_zero, map_zero]))
    exact ⟨m + n, by rw [pow_add, mul_smul, ← hu, ← Scheme.Modules.Hom.app_smul, hm, map_zero]⟩
end GlobalTheory.FlagPull
