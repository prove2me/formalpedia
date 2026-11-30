-- Prove2me | solution 1 for GlobalTheory.ThetaSupport.exists_ne_zero_in_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:17.012125+00:00
-- url     : https://prove2.me/submissions/ffa3369b-246a-4e2d-b92b-a1eceb15f218

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_ThetaSupport_isValueAt_unique
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_ThetaCoord_levelBasis_pow
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_ThetaCoord_levelPoint_eq_lab
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_theta_coordinates
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaSupport
open ThetaCoord
namespace GlobalTheory.ThetaSupport
theorem _root_.solution : Out.Laws → ∀ (g n N' : ℕ), 2 ≤ n → n ^ 2 ∣ N' → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (hg : P.g = g) (ze : Γ(Sp K, ⊤)ˣ) (lev : Out.Level P (N' ^ 2) ze) (v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((Out.baseOver (Sp K)).left, ⊤)), Out.IsThetaPt P N' (levelPoint lev hg) v → ∀ c : Fin (2 * g) → ZMod (N' ^ 2), ∃ d : Fin (2 * g) → ZMod (N' ^ 2), v (c + n • d) ≠ 0 := by
  intro hLaw g n N' hn hdvd K _ _ P hg ze lev v hv c
  obtain ⟨k, hk⟩ := hdvd
  have ho := hv.1
  have hu := hv.2.1
  have := P.isAb.comm
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  have hK : (N' : K) ≠ 0 := by
    have := hu.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
    rw [map_natCast] at this
    exact this.ne_zero
  have hnK : (n : K) ≠ 0 := fun h => hK (by rw [hk]; push_cast; rw [h]; ring)
  obtain ⟨H₁, H₂⟩ := theta_coordinates hLaw g 1 N' 1 N' (by norm_num) (by norm_num)
  obtain ⟨⟨th, t, hth, ht⟩, Hv⟩ := H₁ (Sp K) P hg ze lev v hv
  obtain ⟨-, hli, -⟩ := (H₂ K ho hK P hg ze lev).2.2 th t hth ht
  haveI : Nontrivial Γ((Out.baseOver (Spec (CommRingCat.of K))).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  have h0 : Out.SecM.ofSec P.A (t 0) ≠ 0 := by
    have := hli.ne_zero (fun _ => 0)
    have e : (fun _ : Fin (2 * g) => (((0 : Fin 1) : ℕ) : ZMod (N' ^ 2))) = 0 := funext fun _ => by simp
    simpa only [e] using this
  obtain ⟨x, hx, τ, w, hτ, hw, hw0⟩ := hLaw.goodPt K P n hn hnK (t 0) h0 (levelPoint lev hg c ^ N')
  obtain ⟨d, rfl⟩ := (pow_eq_one_iff (M := N' ^ 2) (d := n) (e := (n * k) * N')
    (by rw [sq]; nth_rewrite 1 [hk]; ring) lev hg x).1 hx
  have e : levelPoint lev hg c ^ N' * levelPoint lev hg d ^ (n * k * N') =
      levelPoint lev hg (c + n • k • d) ^ N' := by
    rw [levelPoint_eq_lab, ← mul_smul, lab_add (levelBasis_pow lev hg), lab_nsmul (levelBasis_pow lev hg), mul_pow,
      ← pow_mul]
  refine ⟨k • d, fun hz => hw0 ?_⟩
  have key := ((Hv th t hth ht).1 (c + n • k • d))
  rw [← e] at key
  obtain ⟨u, hu'⟩ := key τ hτ
  have h₁ := hu' 0
  have e₂ : thetaCoordIdx 1 N' 0 (c + n • k • d) = c + n • k • d := by
    simp [thetaCoordIdx]
  rw [e₂, hz, mul_zero] at h₁
  exact isValueAt_unique P.isLB hτ hw h₁
end GlobalTheory.ThetaSupport
