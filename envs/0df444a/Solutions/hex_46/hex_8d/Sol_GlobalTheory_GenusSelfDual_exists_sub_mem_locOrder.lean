-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.exists_sub_mem_locOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:32.26584+00:00
-- url     : https://prove2.me/submissions/a63ad7a7-0aac-498f-b379-f4db6699d5b2

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_GenusSelfDual_exists_imaginary_integer
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c7.hex_a9.Thm_GlobalTheory_LocalQuad_denseRange_finite_real
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_e3.hex_69.Thm_GlobalTheory_SelfDualGenus_locEmb_coe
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (z : ∀ v : T, LocAlg v.1) : ∃ x : E, ∀ v : T, locEmb v.1 x - z v ∈ locOrder v.1 := by
  have app : ∀ a : ∀ v : T, v.1.adicCompletion (maximalRealSubfield E), ∃ x : maximalRealSubfield E, ∀ v : T,
      locEmb v.1 (x : E) - algebraMap _ (LocAlg v.1) (a v) ∈ locOrder v.1 := by
    intro a
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 (LocalQuad.denseRange_finite_real (maximalRealSubfield E) T)
      (a, 0) 1 one_pos
    refine ⟨x, fun v => ?_⟩
    have h := (dist_le_pi_dist _ _ v).trans ((le_max_left _ _).trans hx.le)
    rw [dist_comm, dist_eq_norm] at h
    rw [locEmb_coe, ← map_sub]
    exact (locOrder v.1).algebraMap_mem ⟨_, Valued.toNormedField.norm_le_one_iff.1 h⟩
  obtain ⟨θ, h0, hθ⟩ := exists_imaginary_integer E
  choose a b hab using fun v : T => exists_coord v.1 h0 hθ (z v)
  obtain ⟨x, hx⟩ := app a
  obtain ⟨y, hy⟩ := app b
  refine ⟨x + y * θ, fun v => ?_⟩
  convert add_mem (hx v) (mul_mem (hy v) (locEmb_mem_locOrder v.1 θ)) using 1
  rw [hab v, map_add, map_mul]
  ring
end GlobalTheory.GenusSelfDual
