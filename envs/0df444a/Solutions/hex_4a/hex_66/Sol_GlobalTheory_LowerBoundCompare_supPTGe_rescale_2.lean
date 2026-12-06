-- Prove2me | solution 2 for GlobalTheory.LowerBoundCompare.supPTGe_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:55.709503+00:00
-- url     : https://prove2.me/submissions/73b0260b-15ce-4d1f-ae42-aff1aa26593f

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_LowerBoundCompare_supPTGe_iff
import Theorems.hex_1b.hex_e6.Thm_GlobalTheory_LowerBoundCompare_genSup_rescale
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable {j : ℕ}
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution (h : LawsCore T) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (ka : WeightFamilies.Wt D j) (a : 𝓞 T.Q.c.F) (ha : a ≠ 0) (H : SupPTGe h j hG fn yP ka) :
    SupPTGe h j hG (rescale fn (a : T.Q.c.F)) yP ka := by
  rw [supPTGe_iff] at H ⊢
  intro Z F hF hZ
  obtain ⟨F', h1, h2, -, h3⟩ := H Z F hF hZ
  have ha' : (a : T.Q.c.F) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hs : ∀ σ : T.Q.c.F →+* ℂ, (recB h).supN j ka σ ((a ^ ka.n) • F') =
      ‖σ (a : T.Q.c.F)‖ ^ ka.n * (recB h).supN j ka σ F' := fun σ => by
    have := (recB h).supN_smul j ka σ ((a : T.Q.c.F) ^ ka.n) F'
    rw [map_pow, norm_pow] at this
    exact this
  refine ⟨(a ^ ka.n) • F', Submodule.smul_mem _ _ h1, fun h0 => h2 ?_, trivial, fun σ => ?_⟩
  · have h4 := hs T.σ₀
    rw [((recB h).supN_eq_zero j ka T.σ₀ _).2 h0] at h4
    have h5 : ‖T.σ₀ (a : T.Q.c.F)‖ ^ ka.n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero _).2 ha'))
    exact ((recB h).supN_eq_zero j ka T.σ₀ _).1 ((mul_eq_zero.1 h4.symm).resolve_left h5)
  · rw [hs, genSup_rescale]
    exact mul_le_mul_of_nonneg_left (h3 σ) (by positivity)
end GlobalTheory.LowerBoundCompare
