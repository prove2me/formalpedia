-- Prove2me | solution 1 for GlobalTheory.Cartier.exists_smul_mem_sections_of_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:37.920493+00:00
-- url     : https://prove2.me/submissions/3e721076-8885-4fa2-a1b5-ffa8b92072fb

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffine
import Theorems.hex_fc.hex_5d.Thm_GlobalTheory_Cartier_SecPowLoc_exists_pow_regularAt_on
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_a0.hex_fb.Thm_GlobalTheory_Cartier_CartierDiv_algebraMap_top
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cartier
open SecPowLoc
namespace GlobalTheory.Cartier
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D : CartierDiv X)
    (x : X) (g : X.functionFieldˣ), D.IsEqn x g → ∀ f : X.functionField, RegAt x (f * g) →
    ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧ s • f ∈ D.sections := by
  intro X _ _ D x g hg f hf
  obtain ⟨U, hxU, hU⟩ := hg.exists_nhds
  obtain ⟨U', hxU', a, ha⟩ := hf.exists_fnOf
  obtain ⟨_, ⟨t, rfl⟩, hxt, htle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (isBasis_basicOpen X) (show x ∈ U ⊓ U' from ⟨hxU, hxU'⟩)
  have hft : ∀ z ∈ X.basicOpen t, D.RegularAt z f := fun z hz => by
    have h1 := regAt_fnOf (htle hz).2 (gen_mem hxU') a
    rw [ha] at h1
    exact (hU z (htle hz).1).regularAt_iff.2 h1
  have hgt : genericPoint X ∈ X.basicOpen t := gen_mem hxt
  have loc : ∀ y : X, ∃ W : X.Opens, y ∈ W ∧ ∃ n : ℕ, ∀ z ∈ W, D.RegularAt z (t ^ n • f) := by
    intro y
    obtain ⟨V, hyV, g', hg'⟩ := D.exists_isEqn_nhds y
    obtain ⟨W, hW, hyW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hyV
    exact ⟨W, hyW, exists_pow_regularAt_on D f t hft W hW g' (fun z hz => hg' z (hWV hz)) hyW hgt⟩
  choose W hyW n hn using loc
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hyW y⟩)
  refine ⟨t ^ (T.sup n + 1), ?_, mem_sections.2 fun z => ?_⟩
  · rw [X.basicOpen_pow t (Nat.succ_pos _)]
    exact hxt
  · obtain ⟨y, hyT, hz⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ z))
    have hle : n y ≤ T.sup n + 1 := (Finset.le_sup hyT).trans (Nat.le_succ _)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    have h2 := (hn y z hz).regAt_mul (regAt_fnOf (U := ⊤) trivial trivial (t ^ (T.sup n + 1 - n y)))
    rwa [← algebraMap_top, ← Algebra.smul_def] at h2
end GlobalTheory.Cartier
