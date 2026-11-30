-- Prove2me | solution 1 for GlobalTheory.Doubling.HasIwasawa.hgtAd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:55.439415+00:00
-- url     : https://prove2.me/submissions/77c1981d-8a3b-49a0-96ae-11f0fb2729d6

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_9a.hex_d3.Thm_GlobalTheory_Doubling_hgtArch_mul
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_Doubling_aH_projArchP
import Theorems.hex_1a.hex_d5.Thm_GlobalTheory_Doubling_aH_projP
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
variable [Submodule.IsLattice E L]
namespace GlobalTheory.Doubling
namespace HasIwasawa
theorem _root_.solution (hI : HasIwasawa σ Q (KAd σ Q L a)) (hc : IsCMExt F E σ) (g : GAd σ Q) :
    hgtAd σ Q L a g = (∏ w, hgtArch σ Q w (bc (compInf F E w) a) (projArch σ Q w g)) *
      ∏ᶠ v, hgtFin σ Q L v (proj σ Q v g) := by
  obtain ⟨p, k, hk, rfl⟩ := hI g
  rw [hgtAd_mul hc p hk, absE_apply]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [map_mul, ← coe_projArchP, hgtArch_mul hc _ ((mem_KAd.1 hk).2 w), aH_projArchP]
  · exact finprod_congr fun v => by rw [map_mul, ← coe_projP, hgtFin_mul _ ((mem_KAd.1 hk).1 v), aH_projP]
end HasIwasawa
end GlobalTheory.Doubling
