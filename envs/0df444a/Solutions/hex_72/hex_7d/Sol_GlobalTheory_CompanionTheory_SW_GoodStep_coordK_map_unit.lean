-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GoodStep.coordK_map_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:22:33.874634+00:00
-- url     : https://prove2.me/submissions/2fe35128-e75a-409e-9e75-2bd7c162231b

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_a4.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensityBlockOneProductStatement
import Definitions.hex_df.hex_b9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeGramScalarAlmostAllStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f3.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarMeasureProdOfAddGroupsStatement
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_1b.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBlockOneAlmostAll
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_CompanionTheory_SW_GoodStep_incl_mul_eq_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_completion_is_local_ring
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_coordinate_haar_measure
import Theorems.hex_c5.hex_03.Thm_GlobalTheory_T_local_lattice_compact_open_unit_volume
import Theorems.hex_af.hex_52.Thm_GlobalTheory_T_map_addHaar_addEquiv_eq_smul_and_eq_of_compact_open
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GoodStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.GoodStep
theorem _root_.solution [NumberField E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ)
    (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)) (hlam : IsStdV v lam) (t : F) (ht : t ≠ 0)
    (htv : Valued.v (algebraMap F (Fv F v) t) = 1) (d : ℕ) (b : Module.Basis (Fin d) F E) :
    (coordK (Fv F v) b lam).map (fun y => inclR (Fv F v) (algebraMap F E t) * y) =
      (1 : ℝ≥0) • coordK (Fv F v) b lam := by
  obtain ⟨r1, r2, r3, r4, -⟩ := GlobalTheory.T.completion_is_local_ring F v
  haveI := r1
  haveI := r2
  haveI := r3
  haveI := r4
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  obtain ⟨i1, i2, i3, i4, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Fv F v)
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI := hlam.1
  haveI := (GlobalTheory.T.coordinate_haar_measure F E σ hCM (Fv F v) d b lam hlam.1).1
  have hinv : inclR (F := F) (Fv F v) (algebraMap F E t) * inclR (F := F) (Fv F v) (algebraMap F E t⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ht, map_one, map_one]
  let e : (Fv F v ⊗[F] E) ≃+ (Fv F v ⊗[F] E) :=
    { toFun := fun y => inclR (F := F) (Fv F v) (algebraMap F E t) * y
      invFun := fun y => inclR (F := F) (Fv F v) (algebraMap F E t⁻¹) * y
      left_inv := fun y => by
        show _ * (_ * y) = y
        rw [← mul_assoc, mul_comm (inclR (F := F) (Fv F v) (algebraMap F E t⁻¹)), hinv, one_mul]
      right_inv := fun y => by
        show _ * (_ * y) = y
        rw [← mul_assoc, hinv, one_mul]
      map_add' := fun x y => mul_add _ x y }
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  let L : Set (Fv F v ⊗[F] E) := {y | ∀ k, (Algebra.TensorProduct.basis (Fv F v) b).repr y k ∈
    v.adicCompletionIntegers F}
  obtain ⟨c1, c2, c3, -⟩ := GlobalTheory.T.local_lattice_compact_open_unit_volume F E σ hCM d b 1 1 v
  have hLc : IsCompact L := by
    have : L = (fun X : Fin 1 → Fin 1 → Fv F v ⊗[F] E => X 0 0) '' latV b v := by
      ext y
      constructor
      · intro hy
        exact ⟨fun _ _ => y, fun _ _ k => hy k, rfl⟩
      · rintro ⟨X, hX, rfl⟩
        exact fun k => hX 0 0 k
    rw [this]
    exact c1.image (by fun_prop)
  have hLo : IsOpen L := by
    have : L = (fun (y : Fv F v ⊗[F] E) (_ : Fin 1) (_ : Fin 1) => y) ⁻¹' latV b v := by
      ext y
      exact ⟨fun hy _ _ k => hy k, fun hy k => hy 0 0 k⟩
    rw [this]
    exact c2.preimage (by fun_prop)
  have hL0 : L.Nonempty := ⟨0, fun k => c3 0 0 k⟩
  have hmem : ∀ x : Fv F v, algebraMap F (Fv F v) t * x ∈ v.adicCompletionIntegers F ↔
      x ∈ v.adicCompletionIntegers F := by
    intro x
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
      map_mul, htv, one_mul]
  have hL : ∀ y, e y ∈ L ↔ y ∈ L := by
    intro y
    have hk : ∀ k, (Algebra.TensorProduct.basis (Fv F v) b).repr (e y) k =
        algebraMap F (Fv F v) t * (Algebra.TensorProduct.basis (Fv F v) b).repr y k := by
      intro k
      show (Algebra.TensorProduct.basis (Fv F v) b).repr (inclR (F := F) (Fv F v) (algebraMap F E t) * y) k = _
      rw [incl_mul_eq_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    constructor
    · intro h k
      exact (hmem _).1 (hk k ▸ h k)
    · intro h k
      exact hk k ▸ (hmem _).2 (h k)
  have := (GlobalTheory.T.map_addHaar_addEquiv_eq_smul_and_eq_of_compact_open _ _ (coordK (Fv F v) b lam) (coordK (Fv F v) b lam) e he he').2 L L hLc hLo hL0 hL rfl
  rw [one_smul]
  exact this
end GlobalTheory.CompanionTheory.SW.GoodStep
