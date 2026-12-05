-- Prove2me | solution 1 for GlobalTheory.T.arch_unipotent_radical_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:33.196612+00:00
-- url     : https://prove2.me/submissions/df189d98-9c3a-46b9-83f0-5e349ba0966a

import Mathlib
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMemStatement
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_AdelicU_matHom_proj
import Theorems.hex_23.hex_28.Thm_GlobalTheory_AdelicU_matHom_projArch
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_TorFin_compFin_extZeroArch
import Theorems.hex_8b.hex_b4.Thm_GlobalTheory_TorFin_compInf_extZeroArch_ne
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_TorFin_compInf_extZeroArch_self
import Theorems.hex_9d.hex_b7.Thm_GlobalTheory_TorFin_mem_nilRad
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Arch
variable {σ} {w : InfinitePlace F}
end Arch
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.TorFin
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TorFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
theorem embArch_mem_unipRad_of_nilRad : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (x : Fin n → E) (w : InfinitePlace F) (τ : EmbOver E w) (y : GArch σ J w),
    archMat σ J τ y - 1 ∈ nilRad (J.map τ.1) (fun i => τ.1 (x i)) →
    embArch σ J w y ∈ unipRad σ J (Matrix.of fun i (_ : Fin 1) => x i) := by
  intro F E _ _ _ _ _ σ hσ n J _ x w τ y hY
  classical
  set g := embArch σ J w y with hg
  set M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) := (matHom (AF F) σ J g).1 with hM
  set Y := archMat σ J τ y - 1 with hYdef
  set x' : Fin n → ℂ := fun i => τ.1 (x i) with hx'
  obtain ⟨hY1, hY2, hY3⟩ := mem_nilRad.1 hY

  have hinf : ∀ u, M.map (compInf F E u) = (matHom _ σ J (projArch σ J u g)).1 := fun u =>
    (congrArg Units.val (matHom_projArch σ J u g)).symm
  have hinf_ne : ∀ u, u ≠ w → M.map (compInf F E u) = 1 := fun u hu => by
    rw [hinf u, hg, projArch_embArch_ne σ J hu, map_one]; rfl
  have hfin : ∀ v, M.map (compFin F E v) = 1 := fun v => by
    have h := matHom_proj σ J v g
    rw [hg, proj_embArch, map_one] at h
    exact (congrArg Units.val h).symm
  let Φ : AF F ⊗[F] E →+* ℂ := (infEmb τ).comp (compInf F E w)
  have hΦM : M.map Φ = archMat σ J τ y := by
    rw [GlobalTheory.Orb.archMat_apply, ← projArch_embArch_self σ J w y, ← hg, ← hinf w, Matrix.map_map]; rfl
  have hΦi : ∀ e : E, Φ (inclR (F := F) (AF F) e) = τ.1 e := fun e => by
    change infEmb τ ((1 : w.Completion) ⊗ₜ[F] e) = τ.1 e
    rw [infEmb_tmul, map_one, one_mul]

  have key : ∀ z : AF F ⊗[F] E, (∀ u, u ≠ w → compInf F E u z = 0) → (∀ v, compFin F E v z = 0) → Φ z = 0 → z = 0 :=
    fun z h1 h2 h3 => GlobalTheory.AdelicU.Supp.adTens_ext (fun u => by
      by_cases hu : u = w
      · subst hu
        rw [map_zero]
        exact (infEmb_bijective hσ τ).1 (h3.trans (map_zero _).symm)
      · rw [h1 u hu, map_zero]) fun v => by rw [h2 v, map_zero]
  set m := M - 1 with hm
  have hmap : ∀ {R : Type} [CommRing R] (ψ : AF F ⊗[F] E →+* R), m.map ψ = M.map ψ - 1 := fun ψ => by
    change ψ.mapMatrix (M - 1) = _
    rw [map_sub, map_one]; rfl
  have hm_ne : ∀ u, u ≠ w → m.map (compInf F E u) = 0 := fun u hu => by rw [hmap, hinf_ne u hu, sub_self]
  have hm_fin : ∀ v, m.map (compFin F E v) = 0 := fun v => by rw [hmap, hfin v, sub_self]
  have hmΦ : m.map Φ = Y := by rw [hmap, hΦM]
  have hCΦ : (adMat F (Matrix.of fun i (_ : Fin 1) => x i)).map Φ = Matrix.of fun i (_ : Fin 1) => x' i := by
    ext i j; exact hΦi (x i)
  have hrow : ∀ k i, (Formalism.UG.cT (σ : E →+* E) (Matrix.of fun i (_ : Fin 1) => x i) * J).map τ.1 k i =
      (star x' ᵥ* J.map τ.1) i := fun k i => by
    simp only [Matrix.map_apply, Matrix.mul_apply, Formalism.UG.cT, Matrix.transpose_apply, Matrix.of_apply, map_sum,
      map_mul, Matrix.vecMul, dotProduct, Pi.star_apply, hx']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((σ : E →+* E) (x l)) = σ (x l) from rfl, hσ.2.2.2]
  have hRΦ : ∀ k i, (adMat F (Formalism.UG.cT (σ : E →+* E) (Matrix.of fun i (_ : Fin 1) => x i) * J)).map Φ k i =
      (star x' ᵥ* J.map τ.1) i := fun k i => by
    rw [← hrow k i]; exact hΦi _
  refine Subgroup.subset_closure ⟨?_, ?_, ?_⟩
  · ext i j
    refine key _ (fun u hu => ?_) (fun v => ?_) ?_
    · rw [RingHom.map_matrix_mul, hm_ne u hu, Matrix.zero_mul, Matrix.zero_apply]
    · rw [RingHom.map_matrix_mul, hm_fin v, Matrix.zero_mul, Matrix.zero_apply]
    · rw [RingHom.map_matrix_mul, hmΦ, hCΦ]
      have := congrFun hY1 i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · ext k j
    refine key _ (fun u hu => ?_) (fun v => ?_) ?_
    · rw [RingHom.map_matrix_mul, hm_ne u hu, Matrix.mul_zero, Matrix.zero_apply]
    · rw [RingHom.map_matrix_mul, hm_fin v, Matrix.mul_zero, Matrix.zero_apply]
    · rw [RingHom.map_matrix_mul, hmΦ, Matrix.mul_apply]
      simp only [hRΦ]
      have := congrFun hY2 j
      simpa [Matrix.vecMul, dotProduct] using this
  · intro v hv
    have hv' : (star x' ᵥ* J.map τ.1) ⬝ᵥ (fun i => τ.1 (v i)) = 0 := by
      have h0 := congrArg τ.1 (congrFun hv 0)
      rw [RingHom.map_mulVec, Pi.zero_apply, map_zero] at h0
      rw [← h0]
      simp only [Matrix.mulVec, dotProduct, hrow, Function.comp_apply]
    obtain ⟨c, hc⟩ := hY3 _ hv'
    obtain ⟨e, he⟩ := (infEmb_bijective hσ τ).2 c
    refine ⟨fun _ => extZeroArch w e, funext fun i => sub_eq_zero.1 (key _ (fun u hu => ?_) (fun v' => ?_) ?_)⟩
    · rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec, hm_ne u hu, Matrix.zero_mulVec,
        show (compInf F E u ∘ fun _ : Fin 1 => extZeroArch w e) = 0 from funext fun _ => compInf_extZeroArch_ne hu e,
        Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
    · rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec, hm_fin v', Matrix.zero_mulVec,
        show (compFin F E v' ∘ fun _ : Fin 1 => extZeroArch w e) = 0 from funext fun _ => compFin_extZeroArch w v' e,
        Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
    · rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec, hmΦ, hCΦ]
      have hΦe : Φ (extZeroArch w e) = c := by
        change infEmb τ (compInf F E w (extZeroArch w e)) = c
        rw [compInf_extZeroArch_self, he]
      have h1 : (Φ ∘ fun j => inclR (F := F) (AF F) (v j)) = fun j => τ.1 (v j) := funext fun j => hΦi (v j)
      rw [h1, hc]
      simp [Matrix.mulVec, dotProduct, hΦe, mul_comm]
end GlobalTheory.TorFin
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
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.TorFin
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (x : Fin n → E) (w : InfinitePlace F) (τ : EmbOver E w) (y : GArch σ J w), archMat σ J τ y - 1 ∈ nilRad (J.map τ.1) (fun i => τ.1 (x i)) → embArch σ J w y ∈ unipRad σ J (Matrix.of fun i (_ : Fin 1) => x i) := by
  first | exact @GlobalTheory.TorFin.embArch_mem_unipRad_of_nilRad | exact GlobalTheory.TorFin.embArch_mem_unipRad_of_nilRad | (intros; apply GlobalTheory.TorFin.embArch_mem_unipRad_of_nilRad <;> assumption)
