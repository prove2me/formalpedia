-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_V_finrank_eq_of_dim_zero_1b29107c9392
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:29:57.985171+00:00
-- url     : https://prove2.me/submissions/d56449a8-4b4b-439a-a60b-7e866624a7aa

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Theorems.hex_af.hex_fe.Thm_P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02
import Theorems.hex_dd.hex_06.Thm_P2M_ChowFormHeightComparison__CF_V_ker_aeval_eq_0b3a3c3ef130
import Theorems.hex_91.hex_ea.Thm_P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace GlobalTheory
namespace TopForm
open LB
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}
variable (p)
end TopForm
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory
section Str
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)]
variable (k X)
end Str
end GlobalTheory
end
end
section
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
namespace ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
variable [IsIntegral Z]
private theorem algX_strHom_top {κ : Type} [Field κ] {Z : Scheme.{0}} [Algebra κ Γ(Z, ⊤)] :
    algX (strHom κ Z) ⊤ = algebraMap κ Γ(Z, ⊤) := by
  ext r
  rw [algebraMap_eq_strHom]
  simp [algX, Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl
end ChowFormHeightComparison₂.CF.V
end
end
section
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
namespace ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
variable [IsIntegral Z]
private theorem evaluation_genericPoint_eq_zero_iff {Z : Scheme.{0}} [IsIntegral Z] {U : Z.Opens}
    (hU : genericPoint Z ∈ U) (a : Γ(Z, U)) :
    Z.evaluation U (genericPoint Z) hU a = 0 ↔ a = 0 := by
  rw [Scheme.evaluation_eq_zero_iff_notMem_basicOpen]
  constructor
  · intro h
    by_contra ha
    apply h
    have hne : Z.basicOpen a ≠ ⊥ := by
      rwa [Ne, basicOpen_eq_bot_iff]
    show genericPoint Z ∈ (Z.basicOpen a : Set Z)
    rw [(genericPoint_spec Z).mem_open_set_iff (Z.basicOpen a).isOpen, Set.univ_inter]
    rwa [Ne, ← Opens.not_nonempty_iff_eq_bot, not_not] at hne
  · rintro rfl
    simp
end ChowFormHeightComparison₂.CF.V
end
end
section
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
namespace ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
variable [IsIntegral Z]
private theorem resG_bijective_of_eq_top {Z : Scheme.{0}} {V : Z.Opens} (hV : V = ⊤) :
    Function.Bijective (resG Z (le_top : V ≤ ⊤)) := by
  subst hV
  have : (homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
  simp only [resG, this, op_id, CategoryTheory.Functor.map_id]
  exact Function.bijective_id
end ChowFormHeightComparison₂.CF.V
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
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
variable [IsIntegral Z]
theorem solution [Algebra κ Γ(Z, ⊤)] {s : Fin m → B.Sec} (hE : Emb (strHom κ Z) s)
    (hd : topologicalKrullDim Z ≤ 0) {k : Fin m} (hk : genericPoint Z ∈ nonzeroLocus (s k)) :
    Module.finrank κ (MvPolynomial (Fin m) κ ⧸ (ptIdeal (strHom κ Z) s (genericPoint Z) ⊔ Ideal.span {X k - 1})) =
      Module.finrank κ Γ(Z, ⊤) := by
  classical
  set η := genericPoint Z
  have hall : ∀ z : Z, z = η := by
    intro z
    have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp hd
    let Sz : IrreducibleCloseds Z := ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
    let U : IrreducibleCloseds Z := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
    have h1 : Sz = U := (hmax Sz).eq_of_le (show (Sz : Set Z) ⊆ U from Set.subset_univ _)
    have h2 : IsGenericPoint z Set.univ := by
      have := congrArg (fun S : IrreducibleCloseds Z => (S : Set Z)) h1
      exact this
    exact h2.eq (genericPoint_spec Z)
  have hW : nonzeroLocus (s k) = ⊤ := eq_top_iff.mpr fun z _ => (hall z) ▸ hk
  obtain ⟨-, t, hsurj, ht⟩ := hE.chart k
  obtain ⟨hJ, htk⟩ := ptIdeal_eq_coneIdeal (p := strHom κ Z) hE.isLB t ht η hk
  letI alg : Algebra κ (Z.residueField η) :=
    ((Z.evaluation ⊤ η trivial).hom.comp (algX (strHom κ Z) ⊤)).toAlgebra
  have hinj : Function.Injective (Z.evaluation (nonzeroLocus (s k)) η hk).hom :=
    (injective_iff_map_eq_zero _).mpr fun a ha => (evaluation_genericPoint_eq_zero_iff hk a).mp ha
  have hker : RingHom.ker (eval₂Hom (algX (strHom κ Z) (nonzeroLocus (s k))) t) =
      ptIdeal (strHom κ Z) s η ⊔ Ideal.span {X k - 1} := by
    rw [hJ, ← ker_aeval_eq _ k htk]
    have hcomp : (Z.evaluation (nonzeroLocus (s k)) η hk).hom.comp (eval₂Hom (algX (strHom κ Z) (nonzeroLocus (s k))) t) =
        (aeval (fun j => Z.evaluation (nonzeroLocus (s k)) η hk (t j)) :
          MvPolynomial (Fin m) κ →ₐ[κ] Z.residueField η).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [evaluation_algX, RingHom.algebraMap_toAlgebra]
      · intro j
        simp
    rw [← RingHom.ker_comp_of_injective _ hinj, hcomp]
    rfl
  let ρ : Γ(Z, ⊤) ≃+* Γ(Z, nonzeroLocus (s k)) :=
    RingEquiv.ofBijective (resG Z (le_top : nonzeroLocus (s k) ≤ ⊤)) (resG_bijective_of_eq_top hW)
  let φ : (MvPolynomial (Fin m) κ ⧸ (ptIdeal (strHom κ Z) s η ⊔ Ideal.span {X k - 1})) ≃+* Γ(Z, ⊤) :=
    (Ideal.quotEquivOfEq hker.symm).trans ((RingHom.quotientKerEquivOfSurjective hsurj).trans ρ.symm)
  have hφ : ∀ c : κ, φ (algebraMap κ _ c) = algebraMap κ Γ(Z, ⊤) c := by
    intro c
    rw [← algX_strHom_top]
    simp only [φ, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp only [ρ, RingEquiv.ofBijective_apply, MvPolynomial.algebraMap_eq, eval₂Hom_C]
    rw [← TopForm.resG_comp_algX (strHom κ Z) (le_top : nonzeroLocus (s k) ≤ ⊤), RingHom.comp_apply]
  exact (AlgEquiv.ofRingEquiv (f := φ) hφ).toLinearEquiv.finrank_eq
