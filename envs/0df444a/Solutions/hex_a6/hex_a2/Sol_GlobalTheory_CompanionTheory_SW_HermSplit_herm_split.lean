-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermSplit.herm_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:41:08.688125+00:00
-- url     : https://prove2.me/submissions/6c1ff27c-741f-4dc4-a333-68d5bc795c47

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
import Theorems.hex_11.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_splitE_mp
import Theorems.hex_3e.hex_a5.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_hermMat_zero_zero
import Theorems.hex_71.hex_90.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_hermMat_zero_succ
import Theorems.hex_4c.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_hermMat_succ_succ
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_coordinate_haar_measure
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSplit
namespace GlobalTheory.CompanionTheory.SW.HermSplit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] [MeasurableSpace R] [BorelSpace R], ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ (lam : Measure R), lam.IsAddHaarMeasure → ∀ n : ℕ, ∃ e : (R × (Fin n → R ⊗[F] E) × HermR R σ n) ≃ₜ HermR R σ (n + 1), (∀ p, (e p : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) 0 0 = p.1 ⊗ₜ[F] (1 : E)) ∧ (∀ p j, (e p : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) 0 (Fin.succ j) = p.2.1 j) ∧ (∀ p i j, (e p : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) (Fin.succ i) (Fin.succ j) = (p.2.2 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i j) ∧ (lam.prod ((Measure.pi fun _ => coordK R b lam).prod (coordHerm R σ b lam n))).map e = coordHerm R σ b lam (n + 1) := by
  intro F E _ _ _ _ _ σ hσ R _ _ _ _ _ _ _ _ _ d b lam hlam n
  obtain ⟨hKring, hKlc, hKsc, hKt2, hsig, htr, -, -, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hσ R
  haveI := hKring
  haveI := hKlc
  haveI := hKsc
  haveI := hKt2
  haveI := hlam
  haveI : BorelSpace (R ⊗[F] E) := ⟨rfl⟩
  haveI hκ := (GlobalTheory.T.coordinate_haar_measure F E σ hσ R d b lam hlam).1
  haveI hHerm : ∀ m, BorelSpace (HermR R σ m) := fun _ => ⟨rfl⟩
  let C := fun m => chartH (F := F) (E := E) (σ := σ) R hσ htr hsig m
  haveI hsc : ∀ m, SecondCountableTopology (HermR R σ m) := fun m => (C m).secondCountableTopology
  have hC : ∀ m, coordHerm R σ b lam m = ((Measure.pi fun _ : Fin m => lam).prod
      (Measure.pi fun _ : Pairs m => coordK R b lam)).map (C m).symm := by
    intro m
    ext s hs
    rw [(C m).symm.measurableEmbedding.map_apply]
    show Measure.comap (C m) _ s = _
    rw [(C m).measurableEmbedding.comap_apply]
    congr 1
    exact (C m).toEquiv.image_eq_preimage_symm s
  let e : (R × (Fin n → R ⊗[F] E) × HermR R σ n) ≃ₜ HermR R σ (n + 1) :=
    ((Homeomorph.refl R).prodCongr ((Homeomorph.refl _).prodCongr (C n))).trans
      ((splitH R (R ⊗[F] E) n).symm.trans (C (n + 1)).symm)
  refine ⟨e, fun p => ?_, fun p j => ?_, fun p i j => ?_, ?_⟩
  · exact hermMat_zero_zero (σ := σ) R n _
  · exact hermMat_zero_succ (σ := σ) R n _ j
  · refine (hermMat_succ_succ (σ := σ) R n _ i j).trans ?_
    have h := congrArg Subtype.val ((chart R hσ n).left_inv p.2.2)
    exact congrFun (congrFun h i) j
  · have hmp := splitE_mp lam (coordK R b lam) n
    have hmp2 : MeasurePreserving (C n).symm ((Measure.pi fun _ : Fin n => lam).prod
        (Measure.pi fun _ : Pairs n => coordK R b lam)) (((Measure.pi fun _ : Fin n => lam).prod
        (Measure.pi fun _ : Pairs n => coordK R b lam)).map (C n).symm) :=
      ⟨(C n).symm.continuous.measurable, rfl⟩
    have hmp4 := ((MeasurePreserving.id lam).prod
      ((MeasurePreserving.id (Measure.pi fun _ : Fin n => coordK R b lam)).prod hmp2)).comp hmp
    rw [hC n, hC (n + 1), ← hmp4.map_eq, Measure.map_map e.continuous.measurable hmp4.measurable]
    congr 1
    funext c
    have hq : (C n) ((C n).symm ((splitE R (R ⊗[F] E) n) c).2.2) = ((splitE R (R ⊗[F] E) n) c).2.2 :=
      (C n).apply_symm_apply _
    show (C (n + 1)).symm ((splitE R (R ⊗[F] E) n).symm (((splitE R (R ⊗[F] E) n) c).1,
      ((splitE R (R ⊗[F] E) n) c).2.1, (C n) ((C n).symm ((splitE R (R ⊗[F] E) n) c).2.2))) = _
    rw [hq]
    exact congrArg _ ((splitE R (R ⊗[F] E) n).symm_apply_apply c)
end GlobalTheory.CompanionTheory.SW.HermSplit
