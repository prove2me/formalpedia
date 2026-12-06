-- Prove2me | solution 1 for GlobalTheory.T.levi_log_modulus_vector
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:14:34.346467+00:00
-- url     : https://prove2.me/submissions/0ae42ccc-d543-4aee-b2f0-f73bdb980271

import Mathlib
import Definitions.hex_4e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviLogModulusVector
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviLogModulusVectorStatement
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_c5.hex_c2.Thm_GlobalTheory_LeviShift_absA_mul
import Theorems.hex_ac.hex_7b.Thm_GlobalTheory_LeviShift_absA_unit
import Theorems.hex_fa.hex_40.Thm_GlobalTheory_LeviSign_cf_apply
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_LeviSign_levi_le
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_LeviVec_bas_mem
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_LeviVec_bas_neg
import Theorems.hex_6a.hex_13.Thm_GlobalTheory_LeviVec_cf_bas
import Theorems.hex_e8.hex_9f.Thm_GlobalTheory_LeviVec_dbas_neg
import Theorems.hex_41.hex_97.Thm_GlobalTheory_LeviVec_detU_res
import Theorems.hex_1c.hex_64.Thm_GlobalTheory_LeviVec_exists_vec
import Theorems.hex_e8.hex_b8.Thm_GlobalTheory_LeviVec_expand
import Theorems.hex_46.hex_85.Thm_GlobalTheory_LeviVec_hR_swap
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Dual
omit [NumberField E]
omit [NumberField F]
end Dual
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Dual
omit [NumberField E]
omit [NumberField F]
end Dual
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Form
variable (hc : CMData F E) (V : HSpace E) {R : Type} [CommRing R] [Algebra F R]
end Form
end GlobalTheory.Cusp
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Form
variable (hc : CMData F E) (V : HSpace E) {R : Type} [CommRing R] [Algebra F R]
end Form
end GlobalTheory.Cusp
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Form
variable (hc : CMData F E) (V : HSpace E) {R : Type} [CommRing R] [Algebra F R]
end Form
end GlobalTheory.Cusp
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Ext
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]
end Ext
end GlobalTheory.Cusp
end
end
section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Groups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
section Act
variable {R : Type} [CommRing R] [Algebra F R]
end Act
end Groups
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Groups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
section Act
variable {R : Type} [CommRing R] [Algebra F R]
end Act
end Groups
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Step
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
end Step
end GlobalTheory.Cusp
end
end
section
noncomputable section
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Step
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
end Step
end GlobalTheory.Cusp
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct Classical
namespace GlobalTheory.LeviVec
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open GlobalTheory.LeviSign
section Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {hc : CMData F E} {V : HSpace E} (Φ : WittFrame V) {R : Type} [CommRing R] [Algebra F R]
theorem detU_neg (u : SV (wittIndex V)) {g : HA R hc.sig V.gram} (hg : g ∈ parab hc V R (Φ.sub u)) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig (detU Φ hc R (-u) g) * detU Φ hc R u g = 1 := by
  let e : Supp u ≃ Supp (-u) := Equiv.subtypeEquivRight fun i => by simp
  let N := (detMat Φ hc R (-u) g).submatrix e e
  have h : (N.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig)).transpose * detMat Φ hc R u g = 1 := by
    ext i j
    have h1 := cf_bas (hc := hc) (R := R) Φ u i j
    rw [cf_apply, ← hR_act hc V g, expand (hc := hc) Φ u (mem_parab.1 hg _ (bas_mem Φ j.2))] at h1
    rw [Matrix.one_apply, ← h1, Matrix.mul_apply]
    let ψ : (Fin V.rank → R ⊗[F] E) →ₗ[R ⊗[F] E] R ⊗[F] E :=
      { toFun := fun y => hLin hc.sig V.gram R y (act hc V g (coordR V R (dbas Φ u i)))
        map_add' := fun y y' => hLin_add_left _ _ _ y y' _
        map_smul' := fun c y => hLin_smul_left _ _ _ c y _ }
    change _ = ψ _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig (hR R hc.sig V.gram (coordR V R (dbas Φ (-u) l))
      (act hc V g (coordR V R (bas Φ (-u) i)))) = hR R hc.sig V.gram _ _
    rw [dbas_neg Φ l.2, bas_neg Φ i.2, ← hR_swap]
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.det_submatrix_equiv_self] at this
  exact this
end Det
end GlobalTheory.LeviVec
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct Classical
namespace GlobalTheory.LeviVec
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open GlobalTheory.LeviSign
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
theorem absA_neg (u : SV (wittIndex V)) {g : GA D V} (hg : g ∈ parab D.sp.cm V (AF D.host.F) (Φ.sub u)) :
    absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) (-u) g) *
      absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) u g) = 1 := by
  have h := detU_neg Φ u hg
  set a := detU Φ D.sp.cm (AF D.host.F) (-u) g
  set b := detU Φ D.sp.cm (AF D.host.F) u g
  have hs : ∀ z, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig z) = z :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a e =>
      change a ⊗ₜ[D.host.F] star (star e) = _
      rw [star_star]
  have ha : IsUnit a := by
    have := (IsUnit.of_mul_eq_one _ h).map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig)
    rwa [hs] at this
  obtain ⟨a', ha'⟩ := ha
  have e : absA D.host.F D.host.E (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig a) = absA D.host.F D.host.E a := by
    rw [← ha', absA_unit, ← Doubling.absE_conjUnit D.sp.cm.sig, ← absA_unit]; rfl
  rw [← e, ← absA_mul, h]
  exact (absA_unit 1).trans (map_one _)
end GlobalTheory.LeviVec
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct Classical
namespace GlobalTheory.LeviVec
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open GlobalTheory.LeviSign
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
theorem exists_levi_vec : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (P : Finset (SV (wittIndex V))), IsPar P → ∀ m ∈ Φ.levi D.sp.cm (AF D.host.F) P, ∃ h : A0 (wittIndex V), ∀ u, vec u ∈ aP P → inner ℝ (vec u) h = - logDelta Φ u m := by
  intro D V Φ P hP m hm
  have hm' : ∀ u, vec u ∈ aP P → m ∈ parab D.sp.cm V (AF D.host.F) (Φ.sub u) := fun u hu =>
    (Subgroup.mem_inf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (levi_le Φ _ P u hu hm) u)
      (Finset.mem_singleton_self u))).1
  have hne : ∀ u, vec u ∈ aP P → (absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) u m) : ℝ) ≠ 0 := fun u hu =>
    NNReal.coe_ne_zero.2 (right_ne_zero_of_mul_eq_one (absA_neg Φ u (hm' u hu)))
  refine exists_vec hP (fun u => - logDelta Φ u m) (fun u hu => ?_) fun u A hu h1 h2 => ?_
  · have h := congrArg NNReal.toReal (absA_neg Φ u (hm' u hu))
    rw [NNReal.coe_mul, NNReal.coe_one] at h
    simp only [logDelta]
    rw [eq_inv_of_mul_eq_one_left h, Real.log_inv]
  · simp only [logDelta]
    rw [detU_res Φ u A (hm' _ h1), absA_mul, NNReal.coe_mul, Real.log_mul (hne _ h1) (hne _ h2), neg_add]
end GlobalTheory.LeviVec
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
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (P : Finset (SV (wittIndex V))), IsPar P → ∀ m ∈ Φ.levi D.sp.cm (AF D.host.F) P, ∃ h : A0 (wittIndex V), ∀ u, vec u ∈ aP P → inner ℝ (vec u) h = - logDelta Φ u m := by
  first | exact @GlobalTheory.LeviVec.exists_levi_vec | exact GlobalTheory.LeviVec.exists_levi_vec | (intros; apply GlobalTheory.LeviVec.exists_levi_vec <;> assumption)
