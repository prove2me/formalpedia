-- Prove2me | solution 1 for GlobalTheory.LevelActionPinned.lift_one_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:09.905847+00:00
-- url     : https://prove2.me/submissions/9bcf69f4-5fe5-4c04-bb53-7c1b161e9d45

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Theorems.hex_e5.hex_cd.Thm_GlobalTheory_LevelActionPinned_mulVec_smul_congr
import Theorems.hex_d6.hex_75.Thm_GlobalTheory_LevelActionPinned_mem_latHat_iff
import Theorems.hex_e7.hex_7e.Thm_GlobalTheory_LevelActionPinned_latGHat_one
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_LevelActionPinned_map_finHom
import Theorems.hex_de.hex_0c.Thm_GlobalTheory_LevelActionPinned_mem_idS_prod
import Theorems.hex_a5.hex_71.Thm_GlobalTheory_LevelActionPinned_fvec_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelActionPinned
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1)
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (hL : V.rank = L.r) {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {M : ℕ} {Mh : Ideal (𝓞 D.host.E)}
    (hM : (∏ PP ∈ L.Pg, PP.asIdeal) * Mh = Ideal.span {(M : 𝓞 D.host.E)}) {k : GA D V}
    (hp : Lev.finE V k ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L) (h1 : Formalism.L2.DIV.rTup β L (Lev.finE V k) = 1) :
    ∀ a ∈ Mh • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1, (finHom V k).val *ᵥ fvec V ι a - fvec V ι a = M • w := by
  obtain ⟨y, hy⟩ := Formalism.L2.DIV.parLev_St hp
  have hred : ∀ i j, (y.val - 1) i j ∈ Formalism.L2.DIV.idS D.host.F (∏ PP ∈ L.Pg, PP.asIdeal) := by
    intro i j
    refine mem_idS_prod _ _ fun PP hP => ?_
    have h2 : Formalism.L2.DIV.upperLeftBlock L.hr (Formalism.L2.DIV.redFn β PP (Lev.finE V k)) = 1 := congrFun h1 ⟨PP, hP⟩
    have h3 := Formalism.L2.DIV.upper_block_val_submatrix L.hr (Formalism.L2.DIV.blockTri_blkOf_le _ _ (Formalism.L2.DIV.parLev_g hp hP))
    rw [h2, ← hy, Formalism.L2.DIV.redFn_frGL] at h3
    have h4 : (1 : Matrix (Fin L.r) (Fin L.r) (Formalism.L2.DIV.kP PP)) (Fin.cast hL i) (Fin.cast hL j) =
      Formalism.L2.DIV.resS D.host.F PP (y.val i j) := congrFun (congrFun h3 (Fin.cast hL i)) (Fin.cast hL j)
    rw [Matrix.sub_apply, map_sub, ← h4]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one, sub_self]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun e => hij (Fin.cast_injective hL e)), map_zero, sub_self]
  intro a ha
  refine Submodule.smul_induction_on ha (fun b hb x _ => ?_) ?_
  · rw [fvec_smul]
    exact mulVec_smul_congr (sw D) (SI D) β (mem_latHat_iff h) (latGHat_one V) _ _ (map_finHom hy)
      (Formalism.L2.DIV.oToS D.host.F D.host.E) hM hred hb _ rfl _
      (((GlobalTheory.MarkCoset.latG_spec D V 1).1 _).1 (hι.2 ▸ LinearMap.mem_range_self ι x))
  · rintro x x' ⟨w, hw, e⟩ ⟨w', hw', e'⟩
    refine ⟨w + w', add_mem hw hw', ?_⟩
    rw [smul_add, ← e, ← e', map_add, Matrix.mulVec_add]
    abel
end GlobalTheory.LevelActionPinned
