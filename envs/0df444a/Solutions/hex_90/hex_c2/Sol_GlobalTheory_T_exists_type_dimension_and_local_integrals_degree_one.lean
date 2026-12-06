-- Prove2me | solution 1 for GlobalTheory.T.exists_type_dimension_and_local_integrals_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:08:04.025538+00:00
-- url     : https://prove2.me/submissions/9e052fe5-040b-4a5d-99c4-29dea6d24745

import Mathlib
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOneStatement
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_75.hex_22.Thm_GlobalTheory_HQStepBlocks_blocks_mul
import Theorems.hex_54.hex_11.Thm_GlobalTheory_HQStepBlocks_det_eq_of_bDA_eq_zero
import Theorems.hex_5f.hex_32.Thm_GlobalTheory_HaarMat_exists_haar_intMat
import Theorems.hex_87.hex_19.Thm_GlobalTheory_LGrp_BorelCompletion_nabs_completion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_db.hex_06.Thm_GlobalTheory_Mem_LamMul_dd_val
import Theorems.hex_db.hex_ad.Thm_GlobalTheory_Mem_NrmCompl_exists_isNrm
import Theorems.hex_b2.hex_42.Thm_GlobalTheory_SphCyclic_exists_rep_eqBlocks
import Theorems.hex_31.hex_31.Thm_GlobalTheory_SphCyclic_nrm_eq
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_T_isOpen_isCompact_parahoric_GL_completion
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_T_parahoricTypeRC_mul_inv_mem
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_TypeStep_bAA_one
import Theorems.hex_43.hex_22.Thm_GlobalTheory_TypeStep_bDA_one
import Theorems.hex_bd.hex_e6.Thm_GlobalTheory_TypeStep_bDD_one
import Theorems.hex_74.hex_aa.Thm_GlobalTheory_TypeStep_exists_haar_parJ
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_TypeStep_fvec_out
import Theorems.hex_3e.hex_4e.Thm_GlobalTheory_TypeStep_isOpen_GLint
import Theorems.hex_43.hex_05.Thm_GlobalTheory_TypeStep_levA_val
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_TypeStep_levD_val
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_TypeStep_norm_unitCharExtendedByZero_eq_one
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_TypeStep_nrm_det_GLint
import Theorems.hex_a7.hex_f0.Thm_GlobalTheory_TypeStep_piP_mem
import Theorems.hex_a4.hex_00.Thm_GlobalTheory_TypeStep_unitCharExtendedByZero_det_eq_char_det
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_TypeStep_unitCharExtendedByZero_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
namespace GlobalTheory.SphCyclic
variable {L : Type} [Field L] [NumberField L] {P : HeightOneSpectrum (𝓞 L)}
theorem exists_isUnrM : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) (nrm : AbsoluteValue (P.adicCompletion L) ℝ), IsNrm P nrm → ∀ (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ), (∀ i, IsNu P (ν i)) → ∀ r t j : ℕ, 1 ≤ t → ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (ρ : GL (Fin r) (P.adicCompletion L) × GL (Fin (j * t)) (P.adicCompletion L) →* (V ≃ₗᵢ[ℂ] V)), IsUnrM (OP P) nrm r (j * t) (satC nrm ν t (j * t)) ρ := by
  intro L _ _ P nrm hn ν hν r t j _
  letI := GlobalTheory.LocalData.complRel P
  haveI := GlobalTheory.LocalData.isLocalField P
  haveI : (Valued.v : Valuation (P.adicCompletion L) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have he := ValuativeRel.isEquiv (ValuativeRel.valuation (P.adicCompletion L))
    (Valued.v : Valuation (P.adicCompletion L) (WithZero (Multiplicative ℤ)))
  have hK : GlobalTheory.SplitWeil.KO (P.adicCompletion L) (Fin (j * t)) = GLint (OP P) (j * t) := by
    ext g
    rw [GlobalTheory.SplitFlip.mem_KO_iff]
    simp only [he.le_one_iff_le_one, Valuation.mem_integer_iff]
    exact Iff.rfl
  obtain ⟨V, _, _, ρ, h1, h2, v, h3, h4, φ, κ, h5, h6, h7, h8, h9, h10⟩ :=
    @exists_rep_eqBlocks (P.adicCompletion L) _ _ _ _ j t (instMeasGL _) (instBorelGL _) (fun a => ν (a + 1))
      (fun a => (hν _).unitary) (fun a x hx => (hν _).unr x (he.eq_one_iff_eq_one.1 hx))
      (GL (Fin r) (P.adicCompletion L)) _ _
  rw [hK] at h4 h6 h9 h10
  refine ⟨V, inferInstance, inferInstance, ρ, h1, h2, v, h3, fun k₁ _ => h4 k₁, φ, κ, fun b hb k hk => ?_,
    h8.toIsMulLeftInvariant, h9, h10⟩
  have hd : ∀ x, b.val x x ≠ 0 := by
    have := b.det_ne_zero
    rw [det_of_upperTriangular hb] at this
    exact fun x => Finset.prod_ne_zero_iff.1 this x (Finset.mem_univ _)
  have h11 := h5 b (fun x => Units.mk0 _ (hd x)) (fun x y h => hb h) (fun _ => rfl) 1
  rw [mul_one, h7, mul_one] at h11
  rw [h6 b k hk, h11]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h12 : GlobalTheory.SplitWeil.nabs (P.adicCompletion L) (Units.mk0 _ (hd x)) = nrm (b.val x x) :=
    (GlobalTheory.LGrp.BorelCompletion.nabs_completion P _).trans (nrm_eq hn (Units.mk0 _ (hd x))).symm
  rw [h12, satC, chi0, dif_neg (hd x), mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (nrm.pos (hd x))]
  congr 3
  have : ((x : ℕ) : ℝ) = (((x : ℕ) % t : ℕ) : ℝ) + (((x : ℕ) / t : ℕ) : ℝ) * t := by
    exact_mod_cast (Nat.mod_add_div' (x : ℕ) t).symm
  linarith
end GlobalTheory.SphCyclic
end
section
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
namespace GlobalTheory.Mem.LamMul
section Main
theorem lamJ_mul : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) (δ : (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → ∀ (r c : ℕ) (k k' : GL (Fin (r + c)) (P.adicCompletion L)), k ∈ parJ (OP P) (piP P : P.adicCompletion L) r c → k' ∈ parJ (OP P) (piP P : P.adicCompletion L) r c → lamJ δ (k * k') = lamJ δ k * lamJ δ k' := by
  intro L _ _ P δ hδ r c k k' hk hk'
  have hO : ∀ x ∈ OP P, Valued.v x ≤ 1 := fun x hx => hx
  have hε : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hπ : Valued.v (piP P : P.adicCompletion L) = WithZero.exp (-1 : ℤ) := unif_spec P
  have small : ∀ {g : GL (Fin (r + c)) (P.adicCompletion L)}, g ∈ parJ (OP P) (piP P : P.adicCompletion L) r c →
      ∀ i j, Valued.v ((g : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) (Fin.natAdd r i) (Fin.castAdd c j)) ≤
        WithZero.exp (-1 : ℤ) := by
    intro g hg i j
    obtain ⟨o, ho, e⟩ := hg.2 i j
    have e' : (g : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) (Fin.natAdd r i) (Fin.castAdd c j) =
        (piP P : P.adicCompletion L) * o := e
    rw [e', map_mul, hπ]
    exact mul_le_of_le_one_right' (hO _ ho)
  obtain ⟨ha, hb, hxy⟩ := dd_val hO hε hk.1 hk'.1 (small hk) (small hk')
  unfold lamJ
  set a := (bDD (k : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L))).det with hadef
  set b := (bDD (k' : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L))).det with hbdef
  set x := (bDD ((k * k' : GL (Fin (r + c)) (P.adicCompletion L)) : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L))).det with hxdef
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hab : Valued.v (a * b) = 1 := by rw [map_mul, ha, hb, one_mul]
  have hx : Valued.v x = 1 := by
    have e : x = (x - a * b) + a * b := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, hab]
    rw [hab]
    exact hxy.trans_lt hε
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have tame := hδ.tame (Units.mk0 x hx0 * (Units.mk0 a ha0 * Units.mk0 b hb0)⁻¹) (by
    show Valued.v _ = 1
    simp [hx, ha, hb]) (by
    have e : x * (a * b)⁻¹ - 1 = (x - a * b) * (a * b)⁻¹ := by field_simp
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [e, map_mul, map_inv₀, hab, inv_one, mul_one]
    exact hxy)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at tame
  simp only [chi0, dif_neg hx0, dif_neg ha0, dif_neg hb0, tame, Units.val_mul]
end Main
end GlobalTheory.Mem.LamMul
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.parahoricCharacter_mul_of_tame : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) (δ : (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → ∀ (r c : ℕ) (k k' : GL (Fin (r + c)) (P.adicCompletion L)), k ∈ parJ (OP P) (piP P : P.adicCompletion L) r c → k' ∈ parJ (OP P) (piP P : P.adicCompletion L) r c → lamJ δ (k * k') = lamJ δ k * lamJ δ k' := by
  first | exact @GlobalTheory.Mem.LamMul.lamJ_mul | exact GlobalTheory.Mem.LamMul.lamJ_mul | (intros; apply GlobalTheory.Mem.LamMul.lamJ_mul <;> assumption)
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
namespace GlobalTheory.HQStepBlocks
variable {F : Type} [Field F] {r c : ℕ}
theorem main : ∀ (F : Type) [Field F] (r c : ℕ) (p q : GL (Fin (r + c)) F), bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 → bDA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 ∧ bAA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bAA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) ∧ bDD ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bDD (q : Matrix (Fin (r + c)) (Fin (r + c)) F) ∧ (p : Matrix (Fin (r + c)) (Fin (r + c)) F).det = (bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det * (bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ∧ bDA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 := by
  intro F _ r c p q hp hq
  obtain ⟨h11, -, h21, h22⟩ := blocks_mul (p : Matrix (Fin (r + c)) (Fin (r + c)) F) (q : Matrix _ _ F)
  refine ⟨?_, ?_, ?_, det_eq_of_bDA_eq_zero _ hp, ?_⟩
  · rw [Units.val_mul, h21, hp, hq]; simp
  · rw [Units.val_mul, h11, hq]; simp
  · rw [Units.val_mul, h22, hp]; simp
  · obtain ⟨k11, -, k21, -⟩ := blocks_mul ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F)
      (p : Matrix _ _ F)
    have hone : ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) * (p : Matrix _ _ F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hone, hp, Matrix.mul_zero, add_zero] at k11 k21
    have e11 : bAA (1 : Matrix (Fin (r + c)) (Fin (r + c)) F) = 1 := by
      ext i j; simp [bAA, Matrix.one_apply]
    have e21 : bDA (1 : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 := by
      ext i j; simp [bDA, Matrix.one_apply, Fin.ext_iff]; omega
    rw [e11] at k11
    rw [e21] at k21
    have hA : bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bAA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 1 :=
      mul_eq_one_comm.mp k11.symm
    calc bDA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F)
        = bDA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) *
            (bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bAA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F)) := by
          rw [hA, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, ← k21, Matrix.zero_mul]
end GlobalTheory.HQStepBlocks
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.blockUpperTriangular_GL_mul_det_inv : ∀ (F : Type) [Field F] (r c : ℕ) (p q : GL (Fin (r + c)) F), bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 → bDA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 ∧ bAA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bAA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) ∧ bDD ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bDD (q : Matrix (Fin (r + c)) (Fin (r + c)) F) ∧ (p : Matrix (Fin (r + c)) (Fin (r + c)) F).det = (bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det * (bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ∧ bDA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 := by
  first | exact @GlobalTheory.HQStepBlocks.main | exact GlobalTheory.HQStepBlocks.main | (intros; apply GlobalTheory.HQStepBlocks.main <;> assumption)
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem bDA_inv {p : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    bDA ((p⁻¹ : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 :=
  (GlobalTheory.T.blockUpperTriangular_GL_mul_det_inv F r c p p hp hp).2.2.2.2
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem bDA_mul {p q : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    bDA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 :=
  (GlobalTheory.T.blockUpperTriangular_GL_mul_det_inv F r c p q hp hq).1
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem bAA_mul {p q : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    bAA ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) =
      bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bAA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) :=
  (GlobalTheory.T.blockUpperTriangular_GL_mul_det_inv F r c p q hp hq).2.1
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem bDD_mul {p q : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    bDD ((p * q : GL (Fin (r + c)) F) : Matrix (Fin (r + c)) (Fin (r + c)) F) =
      bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F) * bDD (q : Matrix (Fin (r + c)) (Fin (r + c)) F) :=
  (GlobalTheory.T.blockUpperTriangular_GL_mul_det_inv F r c p q hp hq).2.2.1
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem chiP_mul (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) {p q : GL (Fin (r + c)) F}
    (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    chiP nrm δ (p * q) = chiP nrm δ p * chiP nrm δ q := by
  unfold chiP
  rw [bAA_mul hp hq, bDD_mul hp hq, det_mul, det_mul, map_mul, map_mul, unitCharExtendedByZero_mul,
    Real.mul_rpow (nrm.nonneg _) (nrm.nonneg _), Real.mul_rpow (nrm.nonneg _) (nrm.nonneg _)]
  push_cast
  ring
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
theorem lev_mul {p q : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    ((levA (p * q), levD (p * q)) : GL (Fin r) F × GL (Fin c) F) = (levA p, levD p) * (levA q, levD q) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simp only [Prod.fst_mul, Units.val_mul]
    rw [levA_val (bDA_mul hp hq), levA_val hp, levA_val hq, bAA_mul hp hq]
  · simp only [Prod.snd_mul, Units.val_mul]
    rw [levD_val (bDA_mul hp hq), levD_val hp, levD_val hq, bDD_mul hp hq]
end Gen
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Constr
variable {F : Type} [Field F] (O : Subring F) (ϖ : F) (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)) (v₀ : V)
variable {O ϖ nrm δ ρ v₀}
theorem cons (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
    (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
    (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
    {p p' k k' : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hp' : bDA (p' : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) (hk : k ∈ parJ O ϖ r c) (hk' : k' ∈ parJ O ϖ r c)
    (e : p * k = p' * k') :
    (chiP nrm δ p * lamJ δ k) • ρ (levA p, levD p) v₀ = (chiP nrm δ p' * lamJ δ k') • ρ (levA p', levD p') v₀ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = p' * q := ⟨p'⁻¹ * p, by simp⟩
  have hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 := by
    have := bDA_mul (bDA_inv hp') hp
    simpa using this
  have hkq : k' = q * k := (mul_left_cancel (a := p') (by rw [← mul_assoc]; exact e)).symm
  have hqJ : q ∈ parJ O ϖ r c := by
    have : q = k' * k⁻¹ := by rw [hkq]; simp
    rw [this]
    exact (hgrp _ _ hk' (hgrp _ _ hk hk).2).1
  obtain ⟨h1, h2⟩ := hfix q hqJ hq
  rw [chiP_mul nrm δ hp' hq, lev_mul hp' hq, hkq, hlam _ _ hqJ hk, map_mul]
  show (chiP nrm δ p' * chiP nrm δ q * lamJ δ k) • (ρ (levA p', levD p')) ((ρ (levA q, levD q)) v₀) = _
  rw [h1, h2, mul_assoc]
end Constr
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Mem
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
include hgrp hlam hfix
theorem fvec_eq {p k : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hk : k ∈ parJ O ϖ r c) :
    fvec O ϖ nrm δ ρ v₀ (p * k) = (chiP nrm δ p * lamJ δ k) • ρ (levA p, levD p) v₀ := by
  have h : p * k ∈ PJset O ϖ r c := ⟨p, hp, k, hk, rfl⟩
  rw [fvec, dif_pos h]
  have h2 := h.choose_spec.2.choose_spec.1
  have h3 := h.choose_spec.2.choose_spec.2
  exact cons hgrp hlam hfix h.choose_spec.1 hp h2 hk h3.symm
end Mem
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Mem
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
include hgrp
theorem mul_mem_PJ_iff {p g : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    p * g ∈ PJset O ϖ r c ↔ g ∈ PJset O ϖ r c := by
  constructor
  · rintro ⟨p₁, hp₁, k₁, hk₁, e⟩
    refine ⟨p⁻¹ * p₁, bDA_mul (bDA_inv hp) hp₁, k₁, hk₁, ?_⟩
    rw [mul_assoc, ← e]; simp
  · rintro ⟨p₁, hp₁, k₁, hk₁, rfl⟩
    exact ⟨p * p₁, bDA_mul hp hp₁, k₁, hk₁, by rw [mul_assoc]⟩
end Mem
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Mem
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
include hgrp
theorem mul_mem_PJ_iff' {k g : GL (Fin (r + c)) F} (hk : k ∈ parJ O ϖ r c) :
    g * k ∈ PJset O ϖ r c ↔ g ∈ PJset O ϖ r c := by
  constructor
  · rintro ⟨p₁, hp₁, k₁, hk₁, e⟩
    refine ⟨p₁, hp₁, k₁ * k⁻¹, (hgrp _ _ hk₁ (hgrp _ _ hk hk).2).1, ?_⟩
    rw [← mul_assoc, ← e]; simp
  · rintro ⟨p₁, hp₁, k₁, hk₁, rfl⟩
    exact ⟨p₁, hp₁, k₁ * k, (hgrp _ _ hk₁ hk).1, by rw [mul_assoc]⟩
end Mem
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Mem
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
include hgrp hlam hfix
theorem fvec_mem : fvec O ϖ nrm δ ρ v₀ ∈ typeSp O ϖ nrm δ r c ρ := by
  refine ⟨fun p m₁ m₂ hp h1 h2 g => ?_, fun k hk g => ?_⟩
  · have e1 : m₁ = levA p := Units.ext ((levA_val hp).trans h1).symm
    have e2 : m₂ = levD p := Units.ext ((levD_val hp).trans h2).symm
    have hs : (((nrm (m₁ : Matrix (Fin r) (Fin r) F).det ^ ((c : ℝ) / 2) *
          nrm (m₂ : Matrix (Fin c) (Fin c) F).det ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
        ((δ (Matrix.GeneralLinearGroup.det m₂) : ℂˣ) : ℂ)) = chiP nrm δ p := by
      rw [chiP, ← unitCharExtendedByZero_det_eq_char_det, h1, h2]
    rw [hs, e1, e2]
    by_cases hg : g ∈ PJset O ϖ r c
    · obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := hg
      rw [← mul_assoc, fvec_eq hgrp hlam hfix (bDA_mul hp hp₀) hk₀, fvec_eq hgrp hlam hfix hp₀ hk₀,
        chiP_mul nrm δ hp hp₀, lev_mul hp hp₀, map_mul, map_smul, smul_smul]
      rw [mul_assoc]
      rfl
    · rw [fvec_out hgrp hg, fvec_out hgrp (fun h => hg ((mul_mem_PJ_iff hgrp hp).1 h)), map_zero, smul_zero]
  · by_cases hg : g ∈ PJset O ϖ r c
    · obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := hg
      rw [mul_assoc, fvec_eq hgrp hlam hfix hp₀ (hgrp _ _ hk₀ hk).1, fvec_eq hgrp hlam hfix hp₀ hk₀, smul_smul,
        hlam _ _ hk₀ hk]
      congr 1
      ring
    · rw [fvec_out hgrp hg, fvec_out hgrp (fun h => hg ((mul_mem_PJ_iff' hgrp hk).1 h)), smul_zero]
end Mem
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Adic
theorem lev_inv {F : Type} [Field F] {r c : ℕ} {q : GL (Fin (r + c)) F}
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    (levA q)⁻¹ = levA q⁻¹ ∧ (levD q)⁻¹ = levD q⁻¹ := by
  have h := lev_mul hq (bDA_inv hq)
  have hA : levA (q * q⁻¹) = 1 := Units.ext (by rw [mul_inv_cancel, levA_val bDA_one, bAA_one]; rfl)
  have hD : levD (q * q⁻¹) = 1 := Units.ext (by rw [mul_inv_cancel, levD_val bDA_one, bDD_one]; rfl)
  rw [hA, hD] at h
  exact ⟨(eq_inv_of_mul_eq_one_right (congrArg Prod.fst h).symm).symm,
    (eq_inv_of_mul_eq_one_right (congrArg Prod.snd h).symm).symm⟩
end Adic
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Adic
theorem lev_mem_GLint {F : Type} [Field F] {O : Subring F} {r c : ℕ} {q : GL (Fin (r + c)) F}
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) (hK : q ∈ GLint O (r + c)) :
    levA q ∈ GLint O r ∧ levD q ∈ GLint O c := by
  have hK' : q⁻¹ ∈ GLint O (r + c) := inv_mem hK
  obtain ⟨e1, e2⟩ := lev_inv hq
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, ⟨fun a b => ?_, fun a b => ?_⟩⟩
  · rw [levA_val hq]; exact hK.1 _ _
  · rw [e1, levA_val (bDA_inv hq)]; exact hK'.1 _ _
  · rw [levD_val hq]; exact hK.1 _ _
  · rw [e2, levD_val (bDA_inv hq)]; exact hK'.1 _ _
end Adic
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Final
variable {L : Type} [Field L] [NumberField L]
theorem exists_typeVec (P : HeightOneSpectrum (𝓞 L)) (δ : (P.adicCompletion L)ˣ →* ℂˣ) (hδ : IsDel P δ)
    (nrm : AbsoluteValue (P.adicCompletion L) ℝ) (hn : IsNrm P nrm) (r c : ℕ)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : GL (Fin r) (P.adicCompletion L) × GL (Fin c) (P.adicCompletion L) →* (V ≃ₗᵢ[ℂ] V)) (v₀ : V) (hv : ‖v₀‖ = 1)
    (hfix₀ : ∀ k₁ ∈ GLint (OP P) r, ∀ k₂ ∈ GLint (OP P) c, ρ (k₁, k₂) v₀ = v₀) :
    ∃ f ∈ typeSp (OP P) (piP P : P.adicCompletion L) nrm δ r c ρ, ∃ U : Set (GL (Fin (r + c)) (P.adicCompletion L)),
      IsOpen U ∧ parJ (OP P) (piP P : P.adicCompletion L) r c ⊆ U ∧
      ∀ k ∈ GLint (OP P) (r + c), ‖f k‖ = U.indicator 1 k := by
  have hgrp := GlobalTheory.T.parahoricTypeRC_mul_inv_mem (P.adicCompletion L) (OP P) (piP P : P.adicCompletion L) (piP_mem P) r c
  have hlam := GlobalTheory.T.parahoricCharacter_mul_of_tame L P δ hδ r c
  have hfix : ∀ q : GL (Fin (r + c)) (P.adicCompletion L), q ∈ parJ (OP P) (piP P : P.adicCompletion L) r c →
      bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q := by
    intro q hq h0
    obtain ⟨h1, h2⟩ := lev_mem_GLint h0 hq.1
    refine ⟨hfix₀ _ h1 _ h2, ?_⟩
    rw [chiP, lamJ, ← levA_val h0, ← levD_val h0, nrm_det_GLint hn h1, nrm_det_GLint hn h2]
    simp
  have hlam1 : lamJ δ (1 : GL (Fin (r + c)) (P.adicCompletion L)) = 1 := by
    rw [lamJ, bDD_one, det_one, chi0, dif_neg one_ne_zero]
    have : Units.mk0 (1 : P.adicCompletion L) one_ne_zero = 1 := Units.ext rfl
    rw [this, map_one, Units.val_one]
  refine ⟨fvec (OP P) (piP P : P.adicCompletion L) nrm δ ρ v₀, fvec_mem hgrp hlam hfix,
    PJset (OP P) (piP P : P.adicCompletion L) r c, ?_, fun k hk => ⟨1, bDA_one, k, hk, (one_mul k).symm⟩,
    fun k hk => ?_⟩
  · have ho := (GlobalTheory.T.isOpen_isCompact_parahoric_GL_completion L P r c).1
    have e : PJset (OP P) (piP P : P.adicCompletion L) r c = ⋃ p : {p : GL (Fin (r + c)) (P.adicCompletion L) //
        bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) = 0},
        (fun g => p.1 * g) '' parJ (OP P) (piP P : P.adicCompletion L) r c := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨p, hp, k, hk, rfl⟩; exact ⟨⟨p, hp⟩, k, hk, rfl⟩
      · rintro ⟨⟨p, hp⟩, k, hk, rfl⟩; exact ⟨p, hp, k, hk, rfl⟩
    rw [e]
    exact isOpen_iUnion fun p => (Homeomorph.mulLeft p.1).isOpenMap _ ho
  · by_cases hg : k ∈ PJset (OP P) (piP P : P.adicCompletion L) r c
    · rw [Set.indicator_of_mem hg, Pi.one_apply]
      obtain ⟨p, hp, k₀, hk₀, rfl⟩ := hg
      rw [fvec_eq hgrp hlam hfix hp hk₀, norm_smul, LinearIsometryEquiv.norm_map, hv, mul_one, norm_mul]
      have hpK : p ∈ GLint (OP P) (r + c) := by
        have : p = p * k₀ * k₀⁻¹ := by simp
        rw [this]; exact mul_mem hk (inv_mem hk₀.1)
      obtain ⟨h1, h2⟩ := lev_mem_GLint hp hpK
      have hc : ‖chiP nrm δ p‖ = 1 := by
        rw [chiP, ← levA_val hp, ← levD_val hp, nrm_det_GLint hn h1, nrm_det_GLint hn h2]
        simp only [Real.one_rpow, mul_one, Complex.ofReal_one, one_mul]
        exact norm_unitCharExtendedByZero_eq_one hδ (levD p).det_ne_zero
      have hl : ‖lamJ δ k₀‖ = 1 := by
        have e := hlam _ _ hk₀ (hgrp _ _ hk₀ hk₀).2
        rw [mul_inv_cancel, hlam1] at e
        have hne : (bDD (k₀ : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L))).det ≠ 0 := by
          intro h0
          simp only [lamJ] at e
          rw [h0] at e
          simp [chi0] at e
        exact norm_unitCharExtendedByZero_eq_one hδ hne
      rw [hc, hl, mul_one]
    · rw [Set.indicator_of_notMem hg, fvec_out hgrp hg, norm_zero]
end Final
end GlobalTheory.TypeStep
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
theorem exists_typeDim_step : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P → ∀ (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → (∀ i, IsNu P (ν i)) → ∀ r t j : ℕ, 1 ≤ t → (∃ n, TypeDimAt P δ ν r t j n) ∧ ∃ z, StepAt P δ ν r t j z := by
  intro L _ _ P _ δ ν hδ hν r t j ht
  obtain ⟨nrm, hn⟩ := GlobalTheory.Mem.NrmCompl.exists_isNrm L P
  obtain ⟨V, i1, i2, ρ, hρ⟩ := GlobalTheory.SphCyclic.exists_isUnrM L P nrm hn ν hν r t j ht
  refine ⟨⟨_, nrm, hn, V, i1, i2, ρ, hρ, rfl⟩, ?_⟩
  letI : MeasurableSpace (P.adicCompletion L) := borel _
  obtain ⟨v₀, hv, hfix, -⟩ := hρ.sph
  obtain ⟨f, hf, U, hU, hJU, hfn⟩ := exists_typeVec P δ hδ nrm hn r (j * t) ρ v₀ hv hfix
  obtain ⟨μ, hμ, hμ1, hμK⟩ := exists_haar_parJ P r (j * t)
  obtain ⟨dx, hdx, -, hdx1⟩ := GlobalTheory.HaarMat.exists_haar_intMat L P (r + (j + 1) * t) (r + j * t)
  set K : Set (GL (Fin (r + j * t)) (P.adicCompletion L)) := ((GLint (OP P) (r + j * t) : Subgroup _) : Set (GL (Fin (r + j * t)) (P.adicCompletion L)))
  have hUm : MeasurableSet U := hU.measurableSet
  have hsub : parJ (OP P) (piP P : P.adicCompletion L) r (j * t) ⊆ K ∩ U := fun x hx => ⟨hx.1, hJU hx⟩
  have hc1 : 1 ≤ μ (K ∩ U) := hμ1 ▸ measure_mono hsub
  have hcT : μ (K ∩ U) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hμK
  set c : ℝ := μ.real (K ∩ U)
  have hcpos : 0 < c := ENNReal.toReal_pos (by positivity) hcT.ne
  have key : ∀ (g : GL (Fin (r + j * t)) (P.adicCompletion L) → V) (a : ℝ),
      (∀ k ∈ K, ‖g k‖ = a * U.indicator 1 k) → mcoef (OP P) μ g 1 = ((a ^ 2 * c : ℝ) : ℂ) := by
    intro g a hg
    unfold mcoef
    have e : ∀ k ∈ K, inner ℂ (g k) (g (k * 1)) =
        ((U.indicator (fun _ => a ^ 2) k : ℝ) : ℂ) := by
      intro k hk
      rw [mul_one, inner_self_eq_norm_sq_to_K, hg k hk]
      by_cases h : k ∈ U <;> simp [h]
    rw [setIntegral_congr_fun (isOpen_GLint P _).measurableSet e, integral_complex_ofReal,
      setIntegral_indicator hUm, setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨_, nrm, hn, V, i1, i2, ρ, hρ, ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • f, Submodule.smul_mem _ _ hf, μ, dx, hμ, hμ1, ?_,
    hdx, hdx1, rfl⟩
  rw [key _ (c ^ (-(1 / 2 : ℝ))) (fun k hk => ?_)]
  · have h2 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]
      norm_num
      exact Real.rpow_neg_one c
    rw [h2, inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one]
  · rw [Pi.smul_apply, norm_smul, hfn k hk, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hcpos.le _)]
end GlobalTheory.TypeStep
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
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P → ∀ (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → (∀ i, IsNu P (ν i)) → ∀ r t j : ℕ, 1 ≤ t → (∃ n, TypeDimAt P δ ν r t j n) ∧ ∃ z, StepAt P δ ν r t j z := by
  first | exact @GlobalTheory.TypeStep.exists_typeDim_step | exact GlobalTheory.TypeStep.exists_typeDim_step | (intros; apply GlobalTheory.TypeStep.exists_typeDim_step <;> assumption)
