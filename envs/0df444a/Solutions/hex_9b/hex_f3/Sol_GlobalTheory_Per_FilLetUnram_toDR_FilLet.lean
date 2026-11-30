-- Prove2me | solution 1 for GlobalTheory.Per.FilLetUnram.toDR_FilLet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:41:17.225053+00:00
-- url     : https://prove2.me/submissions/9fa434af-e38c-44e3-b50a-0e5714d6ed4f

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Theorems.hex_f2.hex_df.Thm_P2M_GlobalTheory_Per_FilLetUnram___mem_DdRE_9f7060c3c946
import Theorems.hex_c4.hex_2d.Thm_GlobalTheory_Per_FilLetUnram_iSupIndep_DdRE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FilLetUnram
namespace GlobalTheory.Per.FilLetUnram
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (τ : K →ₐ[Qp] LL) (a : ℤ), Function.Surjective (algebraMap K₀ K) → τ.comp (IsScalarTower.toAlgHom Qp K₀ K) = W.emb i → FildR PD T.ρ τ a = (FilCris PD T.ρ a ⊓ DcrisL PD T.ρ (W.emb i)).map (ιV PD (LL := LL) (V := T.V)) → GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.toDR (PD := PD) T (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.FilLet W T i τ a) = FildR PD T.ρ τ a := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD LL O _ _ _ _ _ v n W T i τ a hs hτ hF
  apply le_antisymm
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    have hxD : ιV PD (LL := LL) (V := T.V) x ∈ DdRE PD T.ρ τ :=
      ι_mem_DdRE PD T.ρ hs τ (by rw [hτ]; exact hx)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hx')
    have hzD : z ∈ DdRE PD T.ρ τ := by
      have : z = ιV PD (LL := LL) (V := T.V) x - y := by rw [← hyz]; abel
      rw [this]
      exact Submodule.sub_mem _ hxD hy.1
    have hz0 : z = 0 := (Submodule.disjoint_def.1 (iSupIndep_DdRE PD T.ρ τ)) z hzD hz
    rw [← hyz, hz0, add_zero]
    exact hy
  · intro y hy
    have hy' := hy
    rw [hF] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, ⟨hx.2, Submodule.mem_comap.2 (Submodule.mem_sup_left hy)⟩, rfl⟩
end GlobalTheory.Per.FilLetUnram
