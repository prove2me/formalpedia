-- Prove2me | solution 1 for GlobalTheory.T.latticeGaussianSumOfLength_eq_tsum_stabilizer_cosets
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:29.234896+00:00
-- url     : https://prove2.me/submissions/afc0af68-d507-42ef-a39d-c49736e50955

import Mathlib
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosetsStatement
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_d4.hex_c9.Thm_GlobalTheory_StabCosets_afVec_injective
import Theorems.hex_ed.hex_a6.Thm_GlobalTheory_StabCosets_cT_star
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_StabCosets_fmat_mulVec
import Theorems.hex_d7.hex_02.Thm_GlobalTheory_StabCosets_gaussSum_eq
import Theorems.hex_5d.hex_70.Thm_GlobalTheory_StabCosets_length_mulVec
import Theorems.hex_58.hex_60.Thm_GlobalTheory_StabCosets_uMat_mulVec
import Theorems.hex_86.hex_f8.Thm_GlobalTheory_StabCosets_unitary_map
import Theorems.hex_b3.hex_9e.Thm_P2M_GlobalTheory_T_exists_unitary_mulVec_eq_of_form_eq__0940b4c9ce08
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.RatDiscrete
variable (I : AutInst)
end GlobalTheory.RatDiscrete
end
end
section
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.RatDiscrete
variable (I : AutInst)
end GlobalTheory.RatDiscrete
end
end
section
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.RatDiscrete
variable (I : AutInst)
end GlobalTheory.RatDiscrete
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
theorem exists_isImage (γ : GL (Fin I.n) I.E) (hγ : γ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J) :
    ∃ a, IsImage I (γ : Matrix (Fin I.n) (Fin I.n) I.E) a := by
  classical
  have hu : Formalism.UG.cT (starRingEnd I.E) (γ : Matrix (Fin I.n) (Fin I.n) I.E) * I.J * γ = I.J := hγ
  obtain ⟨-, hconj, -⟩ := I.cm.cmUnram
  have hinf : ∀ v, ∃ u : Formalism.REAL.UJ (I.ε v),
      uMat u = (I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v := by
    intro v
    have hQu : IsUnit (I.P v) := I.P_unit v
    have hQQ : I.P v * (I.P v)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQu)
    have hQQ' : ((I.P v)⁻¹)ᴴ * (I.P v)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hQQ, Matrix.conjTranspose_one]
    have hNu : IsUnit ((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v)) :=
      γ.isUnit.map (I.φ v).mapMatrix
    have hM : IsUnit ((I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v) :=
      ((Matrix.isUnit_nonsing_inv_iff.2 hQu).mul hNu).mul hQu
    have hφ : ((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v))ᴴ * I.J.map (I.φ v) *
        (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) = I.J.map (I.φ v) := by
      rw [← cT_star]
      refine unitary_map (starRingEnd I.E) (starRingEnd ℂ) (I.φ v) (fun e => ?_) I.J _ hu
      rw [starRingEnd_apply (x := e)]
      exact (hconj (I.φ v) e).symm
    have hin : ((I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)ᴴ *
        Formalism.REAL.Jm (I.ε v) * ((I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v) =
        Formalism.REAL.Jm (I.ε v) := by
      rw [← I.P_spec v]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((I.P v)⁻¹ᴴ) ((I.P v)ᴴ), hQQ', Matrix.one_mul,
        ← Matrix.mul_assoc (I.P v) ((I.P v)⁻¹), hQQ, Matrix.one_mul]
      rw [show ∀ X : Matrix (Fin I.n) (Fin I.n) ℂ, ((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v))ᴴ *
          (I.J.map (I.φ v) * ((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * X)) =
          (((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v))ᴴ * I.J.map (I.φ v) *
            (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v)) * X from
          fun X => by simp only [Matrix.mul_assoc], hφ]
    refine ⟨⟨hM.unit, ?_⟩, hM.unit_spec⟩
    show Formalism.REAL.inUJ (I.ε v) (hM.unit : Matrix (Fin I.n) (Fin I.n) ℂ)
    unfold Formalism.REAL.inUJ
    rw [hM.unit_spec]
    exact hin
  have hsig : ∀ e : I.E, Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) e) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (starRingEnd I.E e) := by
    intro e
    first
    | rfl
    | simp [Formalism.UG.sigR, Formalism.UG.inclE, Formalism.BasicNotions.CMData.sig]
  have hfin : ∃ h : I.Gf, I.fmat h =
      (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)) := by
    refine ⟨⟨Matrix.GeneralLinearGroup.map (Formalism.UG.inclE (F := I.F) (Af I.F)) γ, ?_⟩, rfl⟩
    exact unitary_map (starRingEnd I.E) (Formalism.UG.sigR I.cm.sig (Af I.F))
      (Formalism.UG.inclE (F := I.F) (Af I.F)) hsig I.J _ hu
  choose u hu' using hinf
  obtain ⟨h, hh⟩ := hfin
  refine ⟨(u, h), ?_⟩
  unfold IsImage
  exact ⟨hu', hh⟩
end GlobalTheory.StabCosets
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
theorem gaussAt_mul {γ a} (h : IsImage I γ a) (y : Fin I.n → I.E) (g : I.GA) :
    gaussAt I (γ *ᵥ y) (a * g) = gaussAt I y g := by
  have hmem : ∀ h' : I.Gf, (γ *ᵥ y ∈ lamX I (1, a.2 * h') ↔ y ∈ lamX I (1, h')) := by
    intro h'
    rw [(GlobalTheory.PointLattice.lamX_selfDual I _).1, (GlobalTheory.PointLattice.lamX_selfDual I _).1]
    have e1 : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((γ *ᵥ y) i)) = I.fmat a.2 *ᵥ afVec I y :=
      (fmat_mulVec h y).symm
    have e2 : I.fmat ((1, a.2 * h') : I.GA).2⁻¹ * I.fmat a.2 = I.fmat ((1, h') : I.GA).2⁻¹ := by
      show I.fmat (a.2 * h')⁻¹ * I.fmat a.2 = I.fmat h'⁻¹
      simp only [AutInst.fmat, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc,
        Subgroup.coe_inv, Units.inv_mul, Matrix.mul_one]
    rw [e1, Matrix.mulVec_mulVec, e2]
    rfl
  unfold gaussAt
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← uMat_mulVec h y v, Prod.fst_mul, Pi.mul_apply]
    congr 2
    show ((((a.1 v * g.1 v : Formalism.REAL.UJ (I.ε v)) : (Matrix (Fin I.n) (Fin I.n) ℂ)ˣ) :
      Matrix (Fin I.n) (Fin I.n) ℂ))⁻¹ *ᵥ (uMat (a.1 v) *ᵥ infVec I v y) = (uMat (g.1 v))⁻¹ *ᵥ infVec I v y
    rw [Subgroup.coe_mul, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · by_cases hy : y ∈ lamX I (1, g.2)
    · have h1 : a.2 * g.2 ∈ {h' : I.Gf | γ *ᵥ y ∈ lamX I (1, h')} := (hmem g.2).2 hy
      have h2 : g.2 ∈ {h' : I.Gf | y ∈ lamX I (1, h')} := hy
      simp only [Prod.snd_mul, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
    · have h1 : a.2 * g.2 ∉ {h' : I.Gf | γ *ᵥ y ∈ lamX I (1, h')} := fun h0 => hy ((hmem g.2).1 h0)
      have h2 : g.2 ∉ {h' : I.Gf | y ∈ lamX I (1, h')} := hy
      simp only [Prod.snd_mul, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
end GlobalTheory.StabCosets
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
theorem gaussSum_cosets : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → ∃ (ι : Type) (_ : Countable ι) (r : ι → I.GA), (∀ i, r i ∈ I.GFset) ∧ (∀ γ ∈ I.GFset, ∃! i, γ * (r i)⁻¹ ∈ stabF I x) ∧ ∀ g, gaussSum I (sgn I.E s) g = ∑' i, gaussAt I x (r i * g) := by
  intro I s x hx
  classical
  have hUJ : ∀ δ : GL (Fin I.n) I.E, δ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J ↔
      (δ : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * δ = I.J := by
    intro δ
    rw [← cT_star]
    exact Iff.rfl
  have hJ : I.Jᴴ = I.J := by
    rw [← cT_star]
    exact I.J_herm
  have hne : star x ⬝ᵥ (I.J *ᵥ x) ≠ 0 := by
    rw [hx]
    unfold sgn
    split <;> simp
  have hE : Countable I.E :=
    Function.Injective.countable (Module.finBasis ℚ I.E).equivFun.injective
  have hW : ∀ y : {y : Fin I.n → I.E // star y ⬝ᵥ (I.J *ᵥ y) = sgn I.E s}, ∃ δ : GL (Fin I.n) I.E,
      δ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J ∧ (δ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ x = y.1 := by
    intro y
    obtain ⟨m, hm, hmx⟩ := GlobalTheory.T.exists_unitary_mulVec_eq_of_form_eq' I.E I.n I.J hJ I.J_det x y.1 (hx.trans y.2.symm) hne
    have hdet : IsUnit m.det := by
      have hd := congrArg Matrix.det hm
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hd
      refine isUnit_iff_ne_zero.2 fun h0 => I.J_det ?_
      simpa [h0] using hd.symm
    have hmU : IsUnit m := (Matrix.isUnit_iff_isUnit_det m).2 hdet
    refine ⟨hmU.unit, (hUJ _).2 ?_, ?_⟩
    · rw [hmU.unit_spec]
      exact hm
    · rw [hmU.unit_spec]
      exact hmx
  choose δ hδU hδx using hW
  have hR : ∀ y, ∃ a, IsImage I (((δ y)⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) a :=
    fun y => exists_isImage I _ (inv_mem (hδU y))
  choose r hr using hR
  have hrF : ∀ y, r y ∈ I.GFset := by
    intro y
    obtain ⟨h1, h2⟩ := hr y
    exact ⟨(δ y)⁻¹, inv_mem (hδU y), h1, h2⟩
  refine ⟨{y : Fin I.n → I.E // star y ⬝ᵥ (I.J *ᵥ y) = sgn I.E s}, inferInstance, r, hrF, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨d, hdU, hd1, hd2⟩ := id hγ
    have hdI : IsImage I (d : Matrix (Fin I.n) (Fin I.n) I.E) γ := by
      unfold IsImage
      exact ⟨hd1, hd2⟩
    have key : ∀ y, γ * (r y)⁻¹ ∈ stabF I x ↔ (d : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y.1 = x := by
      intro y
      have hi : IsImage I ((d : Matrix (Fin I.n) (Fin I.n) I.E) * (δ y : Matrix (Fin I.n) (Fin I.n) I.E))
          (γ * (r y)⁻¹) := by
        have hinv := isImage_inv I (hr y)
        rw [inv_inv] at hinv
        exact isImage_mul I hdI hinv
      have hmemF : γ * (r y)⁻¹ ∈ I.GFset :=
        (ratSub I).mul_mem (show γ ∈ ratSub I from hγ) ((ratSub I).inv_mem (show r y ∈ ratSub I from hrF y))
      unfold stabF
      rw [Set.mem_setOf_eq, fmat_mulVec hi, ← Matrix.mulVec_mulVec, hδx y]
      constructor
      · rintro ⟨-, hx'⟩
        exact afVec_injective I hx'
      · intro hx'
        exact ⟨hmemF, by rw [hx']⟩
    have hd' : ((d⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J *
        ((d⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) = I.J := (hUJ _).1 (inv_mem hdU)
    refine ⟨⟨((d⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ x, by rw [length_mulVec hd', hx]⟩,
      (key _).2 ?_, fun y hy => ?_⟩
    · show (d : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ (((d⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    · apply Subtype.ext
      show y.1 = ((d⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ x
      rw [← (key y).1 hy, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro g
    rw [gaussSum_eq]
    refine tsum_congr fun y => ?_
    rw [← gaussAt_mul (hr y) y.1 g]
    congr 1
    rw [← hδx y, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
end GlobalTheory.StabCosets
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → ∃ (ι : Type) (_ : Countable ι) (r : ι → I.GA), (∀ i, r i ∈ I.GFset) ∧ (∀ γ ∈ I.GFset, ∃! i, γ * (r i)⁻¹ ∈ stabF I x) ∧ ∀ g, gaussSum I (sgn I.E s) g = ∑' i, gaussAt I x (r i * g) := by
  first | exact @GlobalTheory.StabCosets.gaussSum_cosets | exact GlobalTheory.StabCosets.gaussSum_cosets | (intros; apply GlobalTheory.StabCosets.gaussSum_cosets <;> assumption)
