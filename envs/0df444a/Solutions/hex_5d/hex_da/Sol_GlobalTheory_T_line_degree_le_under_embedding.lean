-- Prove2me | solution 1 for GlobalTheory.T.line_degree_le_under_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:06:39.393802+00:00
-- url     : https://prove2.me/submissions/f73bde7d-9efe-47a1-a291-d41a09005473

import Mathlib
import Definitions.hex_93.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbedding
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_99.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbeddingStatement
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_LineDegMono_exists_smul_mem_lineLat
import Theorems.hex_e3.hex_52.Thm_GlobalTheory_LineDegMono_latRank_lineLat_le
import Theorems.hex_1e.hex_27.Thm_GlobalTheory_LineDegMono_one_le_latRank_of_mem
import Theorems.hex_e6.hex_53.Thm_ReciprocityTheory_GeometryOfNumbersTheory_deg_le_deg_add
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory.LineDegMono
theorem GlobalTheory.deg_lineLat_le_deg_lineLat_map : ∀ (K' : Type) [Field K'] [NumberField K'] (n m : ℕ)
    (hW' : HermFam K' (Fin n → K')) (h' : HermFam K' (Fin m → K')) (β : (Fin n → K') →ₗ[K'] (Fin m → K'))
    (M' : Submodule (𝓞 K') (Fin n → K')) (M : Submodule (𝓞 K') (Fin m → K')) (x : Fin n → K'),
    Function.Injective β → (∀ σ y z, h'.form σ (β y) (β z) = hW'.form σ y z) → Full M' → Full M →
    (∀ y ∈ M', β y ∈ M) → x ≠ 0 → deg hW' (lineLat M' x) ≤ deg h' (lineLat M (β x)) := by
  intro K' _ _ n m hW' h' β M' M x hβ hiso hM' hM hβM hx
  have hβx : β x ≠ 0 := fun h0 => hx (hβ (by rw [h0, map_zero]))
  have hE'fg : (lineLat M' x).FG := Submodule.FG.of_le hM'.1 inf_le_left
  have hEfg : (lineLat M (β x)).FG := Submodule.FG.of_le hM.1 inf_le_left
  have hmap : ∀ y ∈ lineLat M' x, β y ∈ lineLat M (β x) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton] at hy2
    obtain ⟨c, rfl⟩ := hy2
    refine Submodule.mem_inf.mpr ⟨hβM _ hy1, ?_⟩
    rw [Submodule.restrictScalars_mem, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨d, hd, hdx⟩ := exists_smul_mem_lineLat hM' x
  have hdK : algebraMap (𝓞 K') K' d ≠ 0 := by simpa using hd
  have hdx0 : d • x ≠ 0 := by rw [← algebraMap_smul K' d x]; exact smul_ne_zero hdK hx
  have hβdx0 : β (d • x) ≠ 0 := fun h0 => hdx0 (hβ (by rw [h0, map_zero]))
  have hr' : latRank K' (lineLat M' x) = 1 :=
    le_antisymm (latRank_lineLat_le M' hx) (one_le_latRank_of_mem hdx hdx0)
  have hr : latRank K' (lineLat M (β x)) = 1 :=
    le_antisymm (latRank_lineLat_le M hβx) (one_le_latRank_of_mem (hmap _ hdx) hβdx0)
  obtain ⟨w, hw⟩ := exists_isFrame (lineLat M (β x)) hEfg
  have hnn : ∀ σ i, 0 ≤ h'.nrm σ (w i) := fun σ i => Real.sqrt_nonneg _
  have key := deg_le_deg_add hW' h' (lineLat M' x) (lineLat M (β x)) hE'fg hEfg β hβ hmap
    (fun _ => 1) (fun σ => 1 + ∑ i, h'.nrm σ (w i)) (fun _ => one_pos)
    (fun σ => add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hnn σ i))
    (fun σ k v => by
      have : h'.gram σ (fun i => β (v i)) = hW'.gram σ v := by
        ext i j; simp only [HermFam.gram, Matrix.of_apply, hiso]
      rw [this]; simpa using Matrix.PosSemidef.zero)
    w hw (fun σ i => by
      have := Finset.single_le_sum (fun j _ => hnn σ j) (Finset.mem_univ i)
      linarith)
  have hml : meanLog K' (fun _ => (1 : ℝ)) = 0 := by simp [meanLog]
  have hrr : ((latRank K' (lineLat M (β x)) : ℝ) - latRank K' (lineLat M' x)) = 0 := by
    rw [hr, hr']; simp
  rw [hml, hrr] at key
  simpa using key
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (K' : Type) [Field K'] [NumberField K'] (n m : ℕ) (hW' : HermFam K' (Fin n → K')) (h' : HermFam K' (Fin m → K')) (β : (Fin n → K') →ₗ[K'] (Fin m → K')) (M' : Submodule (𝓞 K') (Fin n → K')) (M : Submodule (𝓞 K') (Fin m → K')) (x : Fin n → K'), Function.Injective β → (∀ σ y z, h'.form σ (β y) (β z) = hW'.form σ y z) → Full M' → Full M → (∀ y ∈ M', β y ∈ M) → x ≠ 0 → deg hW' (lineLat M' x) ≤ deg h' (lineLat M (β x)) := by
  first | exact @GlobalTheory.deg_lineLat_le_deg_lineLat_map | exact GlobalTheory.deg_lineLat_le_deg_lineLat_map | (intros; apply GlobalTheory.deg_lineLat_le_deg_lineLat_map <;> assumption)
