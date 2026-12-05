-- Prove2me | solution 1 for GlobalTheory.T.inertPlace_stabilizer_two_factor_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:12:17.364678+00:00
-- url     : https://prove2.me/submissions/8dc98850-5fbc-459a-aaca-db03a2882a4c

import Mathlib
import Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecomposition
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_67.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecompositionStatement
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_DblVacGauss_invOf_two_smul_mem_latAt
import Theorems.hex_c0.hex_76.Thm_GlobalTheory_InertLocField_at_liftT
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_InertLocField_evFin_one_sub
import Theorems.hex_87.hex_51.Thm_GlobalTheory_InertLocField_evT_liftT
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_InertLocField_liftV_mul
import Theorems.hex_68.hex_fc.Thm_GlobalTheory_InertSph_Invert_at_of_mem
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_InertSph_Invert_evT_mem_latV
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_InertSph_Invert_evT_smul
import Theorems.hex_2d.hex_f9.Thm_GlobalTheory_InertSph_Invert_latV_fg
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_InertSph_Invert_latV_le
import Theorems.hex_e7.hex_cc.Thm_GlobalTheory_InertSph_Invert_liftT_evT_of_at
import Theorems.hex_b8.hex_b6.Thm_GlobalTheory_InertSph_Invert_mat_ext
import Theorems.hex_a8.hex_2a.Thm_GlobalTheory_InertSph_Invert_mulVec_liftT
import Theorems.hex_37.hex_ff.Thm_GlobalTheory_InertSph_Invert_mulVec_surj
import Theorems.hex_a3.hex_af.Thm_GlobalTheory_InertTwoFac_inv_mem_KAt
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_InertTwoFac_mul_mem_KAt
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_T_cayleyTransform_mem_unitaryLatticeStabilizer
import Theorems.hex_2d.hex_3e.Thm_GlobalTheory_T_exists_pow_idempotent_adelicLattice_mod_prime
import Theorems.hex_c2.hex_9d.Thm_GlobalTheory_T_exists_traceZero_adele_unit_lattice_at_inert_place
import Theorems.hex_f1.hex_55.Thm_GlobalTheory_TwoFacCore_alg
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_TwoFacCore_mk_eq_of
import Theorems.hex_3c.hex_c4.Thm_GlobalTheory_TwoFacCore_sa_gen
import Theorems.hex_0a.hex_86.Thm_GlobalTheory_TwoFacCore_selfAdj_one
import Theorems.hex_3b.hex_ee.Thm_GlobalTheory_TwoFacCore_selfAdj_pow
import Theorems.hex_a9.hex_b7.Thm_GlobalTheory_TwoFacCore_selfAdj_sub
import Theorems.hex_da.hex_73.Thm_GlobalTheory_TwoFacCore_smul_map
import Theorems.hex_55.hex_da.Thm_GlobalTheory_TwoFacCore_surj_of_isUnit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.InertSph
open GlobalTheory.InertLocField GlobalTheory.InertSph.Invert
theorem exists_inv_keeps_latAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d),
    W.L.IsLattice E → ∀ (v : Pl F) (p : ℕ), (p : 𝓞 F) ∈ v.asIdeal → ∀ c : AF F, IsUnit c →
    ∀ M : Matrix (Fin d) (Fin d) (AE F E), At (evFin F v) (M - c • (1 : Matrix (Fin d) (Fin d) (AE F E))) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, ∃ y ∈ GlobalTheory.InertSph.latAt W v, ∃ y' ∈ GlobalTheory.InertSph.latAt W v, z = M *ᵥ y + p • y') →
    ∃ M' : Matrix (Fin d) (Fin d) (AE F E), M * M' = 1 ∧ M' * M = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt W v, M' *ᵥ z ∈ GlobalTheory.InertSph.latAt W v := by
  intro F E _ _ _ _ _ d W hL v p hp c hc M hMc _ hsurj
  have hN := latV_le hp (latV_fg hL v) M hsurj
  have hS := mulVec_surj hL v (M.map (evT E v)) (fun u hu => by
    obtain ⟨y, -, e⟩ := hN u hu
    exact ⟨y, e⟩)
  have hdet : IsUnit (M.map (evT E v)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 hS)
  set Nv := (M.map (evT E v))⁻¹ with hNv
  set s : AF F := 1 - GlobalTheory.LatVac.liftV v 1 with hs
  have hs0 : evFin F v s = 0 := evFin_one_sub v
  have hss : s * s = s := by
    have he : GlobalTheory.LatVac.liftV v (1 : Fv F v) * GlobalTheory.LatVac.liftV v 1 = GlobalTheory.LatVac.liftV v 1 := by
      rw [← liftV_mul, mul_one]
    rw [hs, sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  let M' : Matrix (Fin d) (Fin d) (AE F E) :=
    ((↑hc.unit⁻¹ : AF F) * s) • (1 : Matrix (Fin d) (Fin d) (AE F E)) + Nv.map (liftT E v)
  have hM'v : M'.map (evT E v) = Nv := by
    ext i j
    simp only [M', Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, evT_smul, map_mul, hs0,
      mul_zero, zero_smul, zero_add, evT_liftT]
  have hsM : s • M = (s * c) • (1 : Matrix (Fin d) (Fin d) (AE F E)) := by
    have := hMc s hs0
    rw [smul_sub, sub_eq_zero] at this
    rw [this, smul_smul]
  have hmul : M * M' = 1 := by
    apply mat_ext v
    · have h1 : (M * M').map (evT E v) = M.map (evT E v) * M'.map (evT E v) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      rw [h1, hM'v, hNv, Matrix.mul_nonsing_inv _ hdet]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply, hij]
    · rw [← hs, ← Matrix.smul_mul, hsM, Matrix.smul_mul, Matrix.one_mul]
      simp only [M', smul_add, smul_smul]
      have h0 : (s * c) • Nv.map (liftT E v) = 0 := by
        ext i j
        rw [Matrix.smul_apply, Matrix.map_apply, mul_comm, mul_smul, at_liftT v _ s hs0, smul_zero, Matrix.zero_apply]
      rw [h0, add_zero]
      congr 1
      rw [mul_assoc, ← mul_assoc c, hc.mul_val_inv, one_mul, hss]
  refine ⟨M', hmul, mul_eq_one_comm.1 hmul, fun z hz => ?_⟩
  obtain ⟨y, hy, hu⟩ := hN _ (evT_mem_latV hz)
  have hz' : z = fun i => liftT E v (evT E v (z i)) := funext fun i => (liftT_evT_of_at (at_of_mem hz i)).symm
  rw [hz', mulVec_liftT, hM'v]
  have : (fun i => evT E v (z i)) = (M.map (evT E v)) *ᵥ y := hu
  rw [this, Matrix.mulVec_mulVec, hNv, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact hy
end GlobalTheory.InertSph
end
end
end
end
end
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_inverse_preserving_adelicLatticeAtPlace : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d),
    W.L.IsLattice E → ∀ (v : Pl F) (p : ℕ), (p : 𝓞 F) ∈ v.asIdeal → ∀ c : AF F, IsUnit c →
    ∀ M : Matrix (Fin d) (Fin d) (AE F E), At (evFin F v) (M - c • (1 : Matrix (Fin d) (Fin d) (AE F E))) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, ∃ y ∈ GlobalTheory.InertSph.latAt W v, ∃ y' ∈ GlobalTheory.InertSph.latAt W v, z = M *ᵥ y + p • y') →
    ∃ M' : Matrix (Fin d) (Fin d) (AE F E), M * M' = 1 ∧ M' * M = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt W v, M' *ᵥ z ∈ GlobalTheory.InertSph.latAt W v := by
  first | exact @GlobalTheory.InertSph.exists_inv_keeps_latAt | exact GlobalTheory.InertSph.exists_inv_keeps_latAt | (intros; apply GlobalTheory.InertSph.exists_inv_keeps_latAt <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.TwoFacCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 1000000
theorem units_mod {d : ℕ} (Λ : AddSubgroup (Fin d → AE F E)) (p : ℕ) (K Ki : Matrix (Fin d) (Fin d) (AE F E))
    (β b up um h : AE F E) (N₀ : ℕ) (hKK : K * Ki = 1) (hKiK : Ki * K = 1)
    (hK : ∀ z ∈ Λ, K *ᵥ z ∈ Λ) (hKi : ∀ z ∈ Λ, Ki *ᵥ z ∈ Λ)
    (hsc : ∀ z ∈ Λ, β • z ∈ Λ ∧ b • z ∈ Λ ∧ up • z ∈ Λ ∧ um • z ∈ Λ ∧ h • z ∈ Λ)
    (hb : ∀ z ∈ Λ, (β * b) • z = z) (hh : ∀ z ∈ Λ, (h + h) • z = z) (hp : ∀ z ∈ Λ, ((1 + β) * up) • z = z)
    (hm : ∀ z ∈ Λ, ((1 - β) * um) • z = z)
    (hD : ∀ z ∈ Λ, ∃ y ∈ Λ, ((K + Ki + 1 + 1) ^ (2 * (N₀ + 1))) *ᵥ z - ((K + Ki + 1 + 1) ^ (N₀ + 1)) *ᵥ z = p • y)
    (Y : Matrix (Fin d) (Fin d) (AE F E)) (hY : Y = β • (1 - (K + Ki + 1 + 1) ^ (N₀ + 1))) :
    (∀ z ∈ Λ, Y *ᵥ z ∈ Λ) ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 + Y) *ᵥ y + p • y') ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 - Y) *ᵥ y + p • y') ∧
    (∀ z ∈ Λ, ∃ y ∈ Λ, ∃ y' ∈ Λ, z = (1 + Y + K * (1 - Y)) *ᵥ y + p • y') := by
  have hcomm : ∀ x ∈ ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))),
      ∀ y ∈ ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))), x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hKK, hKiK]
  letI : CommRing (Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))) :=
    Algebra.adjoinCommRingOfComm (AE F E) hcomm
  let φ : (Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))) →+*
      Matrix (Fin d) (Fin d) (AE F E) := (Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))).val.toRingHom
  let kS : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))) :=
    ⟨K, Algebra.subset_adjoin (by simp)⟩
  let kiS : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))) :=
    ⟨Ki, Algebra.subset_adjoin (by simp)⟩
  let cS : AE F E → Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))) :=
    fun c => algebraMap (AE F E) _ c
  have hφk : φ kS = K := rfl
  have hφki : φ kiS = Ki := rfl
  have hφc : ∀ c z, φ (cS c) *ᵥ z = c • z := by
    intro c z
    show (algebraMap (AE F E) (Matrix (Fin d) (Fin d) (AE F E)) c) *ᵥ z = c • z
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  let kT : keepT φ Λ := ⟨kS, fun z hz => hK z hz⟩
  let kiT : keepT φ Λ := ⟨kiS, fun z hz => hKi z hz⟩
  have cmem : ∀ c : AE F E, (∀ z ∈ Λ, c • z ∈ Λ) → cS c ∈ keepT φ Λ := fun c hc z hz => by
    show φ (cS c) *ᵥ z ∈ Λ
    rw [hφc]; exact hc z hz
  let βT : keepT φ Λ := ⟨cS β, cmem β fun z hz => (hsc z hz).1⟩
  let bT : keepT φ Λ := ⟨cS b, cmem b fun z hz => (hsc z hz).2.1⟩
  let upT : keepT φ Λ := ⟨cS up, cmem up fun z hz => (hsc z hz).2.2.1⟩
  let umT : keepT φ Λ := ⟨cS um, cmem um fun z hz => (hsc z hz).2.2.2.1⟩
  let hT : keepT φ Λ := ⟨cS h, cmem h fun z hz => (hsc z hz).2.2.2.2⟩
  let mk := Ideal.Quotient.mk (congI φ Λ p)
  have hK' : mk kT * mk kiT = 1 := by
    have : mk (kT * kiT) = mk 1 := mk_eq_of φ Λ p fun z hz => by
      show (K * Ki) *ᵥ z = (1 : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z
      rw [hKK]
    simpa only [map_mul, map_one] using this
  have hsc2 : ∀ (c c' : AE F E) (z : Fin d → AE F E), φ (cS c * cS c') *ᵥ z = (c * c') • z := by
    intro c c' z
    rw [map_mul, ← Matrix.mulVec_mulVec, hφc, hφc, smul_smul]
  have hb' : mk βT * mk bT = 1 := by
    have : mk (βT * bT) = mk 1 := mk_eq_of φ Λ p fun z hz => by
      show φ (cS β * cS b) *ᵥ z = (1 : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z
      rw [hsc2, hb z hz, Matrix.one_mulVec]
    simpa only [map_mul, map_one] using this
  have hh' : mk hT + mk hT = 1 := by
    have : mk (hT + hT) = mk 1 := mk_eq_of φ Λ p fun z hz => by
      show φ (cS h + cS h) *ᵥ z = (1 : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z
      rw [map_add, Matrix.add_mulVec, hφc, ← add_smul, hh z hz, Matrix.one_mulVec]
    simpa only [map_add, map_one] using this
  have hp' : (1 + mk βT) * mk upT = 1 := by
    have : mk ((1 + βT) * upT) = mk 1 := mk_eq_of φ Λ p fun z hz => by
      show φ ((1 + cS β) * cS up) *ᵥ z = (1 : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z
      have e : (1 + cS β) * cS up = cS ((1 + β) * up) := by simp only [cS, map_add, map_mul, map_one]
      rw [e, hφc, hp z hz, Matrix.one_mulVec]
    simpa only [map_mul, map_add, map_one] using this
  have hm' : (1 - mk βT) * mk umT = 1 := by
    have : mk ((1 - βT) * umT) = mk 1 := mk_eq_of φ Λ p fun z hz => by
      show φ ((1 - cS β) * cS um) *ᵥ z = (1 : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z
      have e : (1 - cS β) * cS um = cS ((1 - β) * um) := by simp only [cS, map_sub, map_mul, map_one]
      rw [e, hφc, hm z hz, Matrix.one_mulVec]
    simpa only [map_mul, map_sub, map_one] using this
  let fT : keepT φ Λ := kT + kiT + 1 + 1
  have hφf : φ ((fT : _)) = K + Ki + 1 + 1 := by
    show φ (kS + kiS + 1 + 1) = K + Ki + 1 + 1
    rw [map_add, map_add, map_add, map_one, hφk, hφki]
  have hD' : (mk kT + mk kiT + 1 + 1) ^ (2 * (N₀ + 1)) = (mk kT + mk kiT + 1 + 1) ^ (N₀ + 1) := by
    have e : mk kT + mk kiT + 1 + 1 = mk fT := by simp only [fT, map_add, map_one]
    rw [e, ← map_pow, ← map_pow]
    refine Ideal.Quotient.eq.mpr fun z hz => ?_
    obtain ⟨y, hy, ey⟩ := hD z hz
    refine ⟨y, hy, ?_⟩
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, map_sub, map_pow, map_pow, hφf,
      Matrix.sub_mulVec]
    exact ey
  obtain ⟨u1, u2, u3⟩ := alg (mk kT) (mk kiT) (mk βT) (mk bT) (mk upT) (mk umT) (mk hT) N₀ hK' hb' hh' hp' hm' hD'
  let YT : keepT φ Λ := βT * (1 - fT ^ (N₀ + 1))
  have hφY : φ (YT : _) = Y := by
    show φ (cS β * (1 - (kS + kiS + 1 + 1) ^ (N₀ + 1))) = Y
    rw [map_mul, map_sub, map_one, map_pow, map_add, map_add, map_add, map_one, hφk, hφki, hY, Algebra.smul_def]
    rfl
  have eY : mk βT * (1 - (mk kT + mk kiT + 1 + 1) ^ (N₀ + 1)) = mk YT := by
    simp only [YT, fT, map_mul, map_sub, map_one, map_pow, map_add]
  rw [eY] at u1 u2 u3
  have u1' : IsUnit (mk (1 + YT)) := by rw [map_add, map_one]; exact u1
  have u2' : IsUnit (mk (1 - YT)) := by rw [map_sub, map_one]; exact u2
  have u3' : IsUnit (mk (1 + YT + kT * (1 - YT))) := by
    rw [map_add, map_add, map_mul, map_sub, map_one]; exact u3
  refine ⟨fun z hz => hφY ▸ YT.2 z hz, ?_, ?_, ?_⟩
  · have s1 := surj_of_isUnit φ Λ p u1'
    have : φ ((1 + YT : keepT φ Λ) : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))) = 1 + Y := by
      show φ (1 + (YT : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))))) = 1 + Y
      rw [map_add, map_one, hφY]
    rwa [this] at s1
  · have s2 := surj_of_isUnit φ Λ p u2'
    have : φ ((1 - YT : keepT φ Λ) : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))) = 1 - Y := by
      show φ (1 - (YT : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))))) = 1 - Y
      rw [map_sub, map_one, hφY]
    rwa [this] at s2
  · have s3 := surj_of_isUnit φ Λ p u3'
    have : φ ((1 + YT + kT * (1 - YT) : keepT φ Λ) : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E))))
        = 1 + Y + K * (1 - Y) := by
      show φ (1 + (YT : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))) +
        kS * (1 - (YT : Algebra.adjoin (AE F E) ({K, Ki} : Set (Matrix (Fin d) (Fin d) (AE F E)))))) = 1 + Y + K * (1 - Y)
      rw [map_add, map_add, map_mul, map_sub, map_one, hφY, hφk]
    rwa [this] at s3
end GlobalTheory.TwoFacCore
end
end
end
end
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.TwoFacCore
set_option maxHeartbeats 1000000
theorem exists_skew_cayley : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ Y : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E),
    At (evFin F v) Y ∧ (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, Y *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    Yᵀ * incM F G.W.J + incM F G.W.J * Y.map (cA σ) = 0 ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + Y) * M = 1 ∧ M * (1 + Y) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 - Y) * M = 1 ∧ M * (1 - Y) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + Y + mat k * (1 - Y)) * M = 1 ∧
      M * (1 + Y + mat k * (1 - Y)) = 1 ∧ ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v w hin k hk
  have hlat : G.W.L.IsLattice E := hT.geo.hW.lat
  obtain ⟨h2v, h3, -⟩ := hT.base.inert v w hin
  have hp0 : 0 < Ideal.absNorm v.asIdeal := by omega
  have hpv : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
  obtain ⟨β, b, up, um, hβat, hβσ, hsc⟩ := GlobalTheory.T.exists_traceZero_adele_unit_lattice_at_inert_place F E σ B hT.base (a + a') G.W v w hin
  have hKK : mat k * mat k⁻¹ = 1 := by
    show mat (k * k⁻¹) = 1
    rw [mul_inv_cancel]; rfl
  have hKiK : mat k⁻¹ * mat k = 1 := by
    show mat (k⁻¹ * k) = 1
    rw [inv_mul_cancel]; rfl
  have hKk : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, mat k *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v := fun z hz => (hk.2 z hz).1
  have hKik : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, mat k⁻¹ *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v := fun z hz => (hk.2 z hz).2
  have hfk : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (mat k + mat k⁻¹ + 1 + 1) *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v := by
    intro z hz
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    exact add_mem (add_mem (add_mem (hKk z hz) (hKik z hz)) hz) hz
  obtain ⟨N, hN0, hN⟩ := GlobalTheory.T.exists_pow_idempotent_adelicLattice_mod_prime F E (a + a') G.W hlat v _ hp0 hpv _ hfk
  obtain ⟨N₀, rfl⟩ : ∃ N₀, N = N₀ + 1 := ⟨N - 1, by omega⟩
  have hh : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (algebraMap (AF F) (AE F E) ⅟(2 : AF F)) • z ∈ GlobalTheory.InertSph.latAt G.W v :=
    fun z hz => by rw [algebraMap_smul]; exact GlobalTheory.DblVacGauss.invOf_two_smul_mem_latAt G.W v h2v hz
  have hh2 : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v,
      (algebraMap (AF F) (AE F E) ⅟(2 : AF F) + algebraMap (AF F) (AE F E) ⅟(2 : AF F)) • z = z := by
    intro z _
    rw [← map_add, ← two_mul, mul_invOf_self', map_one, one_smul]
  obtain ⟨hYk, s1, s2, s3⟩ := units_mod (GlobalTheory.InertSph.latAt G.W v) (Ideal.absNorm v.asIdeal) (mat k) (mat k⁻¹) β b up um
    (algebraMap (AF F) (AE F E) ⅟(2 : AF F)) N₀ hKK hKiK hKk hKik
    (fun z hz => ⟨(hsc z hz).1, (hsc z hz).2.1, (hsc z hz).2.2.1, (hsc z hz).2.2.2.1, hh z hz⟩)
    (fun z hz => (hsc z hz).2.2.2.2.1) hh2 (fun z hz => (hsc z hz).2.2.2.2.2.1) (fun z hz => (hsc z hz).2.2.2.2.2.2)
    hN _ rfl
  set Y := β • (1 - (mat k + mat k⁻¹ + 1 + 1) ^ (N₀ + 1)) with hYdef
  have hYat : At (evFin F v) Y := by
    intro u hu
    rw [hYdef, ← smul_assoc, hβat u hu, zero_smul]
  have hKat : At (evFin F v) (mat k - 1) := hk.1
  have keepAdd : ∀ {A C : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)},
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, A *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, C *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (A + C) *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v :=
    fun hA hC z hz => by rw [Matrix.add_mulVec]; exact add_mem (hA z hz) (hC z hz)
  have keepSub : ∀ {A C : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)},
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, A *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, C *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (A - C) *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v :=
    fun hA hC z hz => by rw [Matrix.sub_mulVec]; exact sub_mem (hA z hz) (hC z hz)
  have keepMul : ∀ {A C : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)},
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, A *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, C *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) →
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (A * C) *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v :=
    fun hA hC z hz => by rw [← Matrix.mulVec_mulVec]; exact hA _ (hC z hz)
  have keepOne : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (1 : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)) *ᵥ z ∈
      GlobalTheory.InertSph.latAt G.W v := fun z hz => by rw [Matrix.one_mulVec]; exact hz
  refine ⟨Y, hYat, hYk, ?_, ?_, ?_, ?_⟩
  ·
    have hsa : SelfAdj σ (incM F G.W.J) (1 - (mat k + mat k⁻¹ + 1 + 1) ^ (N₀ + 1)) :=
      selfAdj_sub (selfAdj_one σ _) (selfAdj_pow (sa_gen k.2 (k⁻¹).2 hKK hKiK) _)
    unfold SelfAdj at hsa
    rw [hYdef, Matrix.transpose_smul, Matrix.smul_mul, hsa, smul_map, hβσ, Matrix.mul_smul, ← AlgHom.mapMatrix_apply,
      neg_smul, add_neg_cancel]
  · refine GlobalTheory.T.exists_inverse_preserving_adelicLatticeAtPlace F E (a + a') G.W hlat v _ hpv 1 isUnit_one _ ?_ (keepAdd keepOne hYk) s1
    rw [one_smul, add_sub_cancel_left]; exact hYat
  · refine GlobalTheory.T.exists_inverse_preserving_adelicLatticeAtPlace F E (a + a') G.W hlat v _ hpv 1 isUnit_one _ ?_ (keepSub keepOne hYk) s2
    intro u hu
    rw [one_smul, sub_sub_cancel_left, smul_neg, hYat u hu, neg_zero]
  · refine GlobalTheory.T.exists_inverse_preserving_adelicLatticeAtPlace F E (a + a') G.W hlat v _ hpv 2 (isUnit_of_invertible _) _ ?_
      (keepAdd (keepAdd keepOne hYk) (keepMul hKk (keepSub keepOne hYk))) s3
    intro u hu
    have e : 1 + Y + mat k * (1 - Y) - (2 : AF F) • (1 : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)) =
        Y + (mat k - 1) - mat k * Y := by
      rw [two_smul, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [e, smul_sub, smul_add, ← Matrix.mul_smul, hYat u hu, hKat u hu, Matrix.mul_zero, add_zero, sub_zero]
end GlobalTheory.TwoFacCore
end
end
end
end
end
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_skew_cayley_inertPlace_stabilizer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ Y : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E),
    At (evFin F v) Y ∧ (∀ z ∈ GlobalTheory.InertSph.latAt G.W v, Y *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    Yᵀ * incM F G.W.J + incM F G.W.J * Y.map (cA σ) = 0 ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + Y) * M = 1 ∧ M * (1 + Y) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 - Y) * M = 1 ∧ M * (1 - Y) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + Y + mat k * (1 - Y)) * M = 1 ∧
      M * (1 + Y + mat k * (1 - Y)) = 1 ∧ ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) := by
  first | exact @GlobalTheory.TwoFacCore.exists_skew_cayley | exact GlobalTheory.TwoFacCore.exists_skew_cayley | (intros; apply GlobalTheory.TwoFacCore.exists_skew_cayley <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
namespace GlobalTheory.InertSph
theorem evFin_invTwo_mem {F : Type} [Field F] [NumberField F] (v : Pl F) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    evFin F v (⅟(2 : AF F)) ∈ v.adicCompletionIntegers F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hv2 : Valued.v (2 : Fv F v) = 1 := by
    have e := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := F) v (2 : 𝓞 F)
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 h2] at e
    rw [← e]; congr 1; exact (map_ofNat (algebraMap (𝓞 F) (Fv F v)) 2).symm
  have hm : evFin F v (⅟(2 : AF F)) * 2 = 1 := by
    rw [← map_ofNat (evFin F v) 2, ← map_mul, invOf_mul_self, map_one]
  have hvm := congrArg Valued.v hm
  rw [map_mul, hv2, mul_one, map_one] at hvm
  exact hvm.le
end GlobalTheory.InertSph
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
namespace GlobalTheory.InertSph
theorem invTwo_smul_mem_latAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d)
    (v : Pl F), (2 : 𝓞 F) ∉ v.asIdeal → ∀ z ∈ GlobalTheory.InertSph.latAt W v, (⅟(2 : AF F)) • z ∈ GlobalTheory.InertSph.latAt W v := by
  intro F E _ _ _ _ _ d W v h2 z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, hv, y, hy, rfl⟩ := hz
    rw [smul_smul]
    refine AddSubgroup.subset_closure ⟨⅟(2 : AF F) * a, ?_, ?_, y, hy, rfl⟩
    · intro u hu
      rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul u a, ha u hu, mul_zero]
    · rw [map_mul]
      exact mul_mem (evFin_invTwo_mem v h2) hv
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
end GlobalTheory.InertSph
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.inv_two_smul_mem_adelicLatticeAtFinitePlace : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d)
    (v : Pl F), (2 : 𝓞 F) ∉ v.asIdeal → ∀ z ∈ GlobalTheory.InertSph.latAt W v, (⅟(2 : AF F)) • z ∈ GlobalTheory.InertSph.latAt W v := by
  first | exact @GlobalTheory.InertSph.invTwo_smul_mem_latAt | exact GlobalTheory.InertSph.invTwo_smul_mem_latAt | (intros; apply GlobalTheory.InertSph.invTwo_smul_mem_latAt <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertTwoFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem twoFac : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ k₁ ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ k₂ ∈ GlobalTheory.InertSph.KAt σ G.W v,
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + mat k₁) * M = 1 ∧ M * (1 + mat k₁) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + mat k₂) * M = 1 ∧ M * (1 + mat k₂) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧ k = k₁ * k₂ := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v w hin k hk
  obtain ⟨Y, hYat, hYint, hYskew, ⟨Np, hNp1, hNp2, hNpi⟩, hm, ⟨ND, hND1, hND2, hNDi⟩⟩ :=
    GlobalTheory.T.exists_skew_cayley_inertPlace_stabilizer F E σ B a a' G X om om' hT v w hin k hk
  obtain ⟨h, hh, hhY⟩ := GlobalTheory.T.cayleyTransform_mem_unitaryLatticeStabilizer F E σ (a + a') G.W v Y hYat hYint hYskew ⟨Np, hNp1, hNp2, hNpi⟩ hm
  have h2 : (2 : 𝓞 F) ∉ v.asIdeal := (hT.base.inert v w hin).1
  have eH : mat h = (1 - Y) * Np := by rw [← hhY, Matrix.mul_assoc, hNp1, Matrix.mul_one]
  have eH' : (1 + Y) * mat h = 1 - Y := by
    rw [eH, ← Matrix.mul_assoc, show (1 + Y) * (1 - Y) = (1 - Y) * (1 + Y) by noncomm_ring, Matrix.mul_assoc, hNp1,
      Matrix.mul_one]
  have eI : mat h⁻¹ * mat h = 1 := by
    show mat (h⁻¹ * h) = 1
    rw [inv_mul_cancel]; rfl
  have intY1 : ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, (1 + Y) *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v := fun z hz => by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]; exact add_mem hz (hYint z hz)
  refine ⟨k * h, mul_mem_KAt hk hh, h⁻¹, inv_mem_KAt hh, ?_, ?_, by group⟩
  · have e : mat (k * h) = mat k * mat h := rfl
    have h1 : (1 + mat (k * h)) * ((1 + Y) * ND) = 1 := by
      have : (1 + mat k * mat h) * (1 + Y) = 1 + Y + mat k * (1 - Y) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hhY]
      rw [e, ← Matrix.mul_assoc, this, hND1]
    refine ⟨(1 + Y) * ND, h1, mul_eq_one_comm.1 h1, fun z hz => ?_⟩
    rw [← Matrix.mulVec_mulVec]; exact intY1 _ (hNDi z hz)
  · have h1 : (1 + mat h⁻¹) * ((⅟(2 : AF F)) • ((1 + Y) * mat h)) = 1 := by
      rw [Matrix.mul_smul]
      have : (1 + mat h⁻¹) * ((1 + Y) * mat h) = (2 : AF F) • (1 : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E)) := by
        have c : (1 + Y) * mat h = mat h * (1 + Y) := eH'.trans hhY.symm
        rw [Matrix.add_mul, Matrix.one_mul, c, ← Matrix.mul_assoc, eI, Matrix.one_mul, hhY, two_smul]
        abel
      rw [this, smul_smul, invOf_mul_self, one_smul]
    refine ⟨_, h1, mul_eq_one_comm.1 h1, fun z hz => ?_⟩
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact GlobalTheory.T.inv_two_smul_mem_adelicLatticeAtFinitePlace F E (a + a') G.W v h2 _ (intY1 _ (hh.2 z hz).1)
end GlobalTheory.InertTwoFac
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ k₁ ∈ GlobalTheory.InertSph.KAt σ G.W v, ∃ k₂ ∈ GlobalTheory.InertSph.KAt σ G.W v,
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + mat k₁) * M = 1 ∧ M * (1 + mat k₁) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧
    (∃ M : Matrix (Fin (a + a')) (Fin (a + a')) (AE F E), (1 + mat k₂) * M = 1 ∧ M * (1 + mat k₂) = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt G.W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt G.W v) ∧ k = k₁ * k₂ := by
  first | exact @GlobalTheory.InertTwoFac.twoFac | exact GlobalTheory.InertTwoFac.twoFac | (intros; apply GlobalTheory.InertTwoFac.twoFac <;> assumption)
