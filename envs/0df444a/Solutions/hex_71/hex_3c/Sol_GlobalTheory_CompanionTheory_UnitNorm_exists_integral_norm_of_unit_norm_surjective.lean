-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.exists_integral_norm_of_unit_norm_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:50:37.904528+00:00
-- url     : https://prove2.me/submissions/f4c1282f-0755-4524-952c-f18fbea04612

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CompanionTheory_UnitNorm_pow_compat
import Theorems.hex_93.hex_1d.Thm_GlobalTheory_CompanionTheory_UnitNorm_exists_norm_eval
import Theorems.hex_43.hex_3b.Thm_GlobalTheory_CompanionTheory_UnitNorm_isUnit_root
import Theorems.hex_7b.hex_b3.Thm_GlobalTheory_CompanionTheory_UnitNorm_adicComplete_intO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution : D0a → IntegralBasisUnramified → TraceOneIntegralElement → N3 → N4 := by
  intro h0a h0b h0c h3
  unfold N4
  intro k E _ _ _ _ _ _ _ _ _ _ _ _ hun σ hgen n γ hγ
  obtain ⟨hval, hint, -, -, -, -⟩ := h0a k E hun σ hgen
  obtain ⟨⟨b, hb, hb'⟩, -, -⟩ := h0b k E hun σ hgen
  obtain ⟨-, x, y, hxy, hdual⟩ := h0c k E hun σ hgen
  haveI := adicComplete_intO k
  haveI : Finite (IsLocalRing.ResidueField (intO k)) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation k))))
  let f : intO k →+* intO E := ((algebraMap k E).comp (intO k).subtype).codRestrict (intO E)
    (fun a => (hint a).2 a.2)
  letI : Algebra (intO k) (intO E) := f.toAlgebra
  haveI : IsScalarTower (intO k) (intO E) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : intO E ≃ₗ[intO k] (Fin (Module.finrank k E) → intO k) :=
    { toFun := fun z i => ⟨b.repr z.1 i, (hb' z.1).1 z.2 i⟩
      invFun := fun v => ⟨∑ i, (v i : k) • b i, (hb' _).2 (fun i => by
        rw [b.repr_sum_self]; exact (v i).2)⟩
      left_inv := fun z => Subtype.ext (b.sum_repr z.1)
      right_inv := fun v => by
        funext i
        apply Subtype.ext
        show b.repr (∑ i, (v i : k) • b i) i = v i
        rw [b.repr_sum_self]
      map_add' := fun z w => by
        funext i
        apply Subtype.ext
        show b.repr (z.1 + w.1) i = b.repr z.1 i + b.repr w.1 i
        simp
      map_smul' := fun a z => by
        funext i
        apply Subtype.ext
        show b.repr (algebraMap k E a.1 * z.1) i = a.1 * b.repr z.1 i
        rw [← Algebra.smul_def]
        simp }
  haveI : Module.Finite (intO k) (intO E) := Module.Finite.equiv e.symm
  haveI : Module.Free (intO k) (intO E) := Module.Free.of_equiv e.symm
  have hmem : ∀ (ρ : E ≃ₐ[k] E) (z : E), z ∈ intO E → ρ z ∈ intO E := fun ρ z hz => by
    have h := hval ρ z
    rw [Valuation.mem_integer_iff] at *
    rwa [h]
  let τ : intO E ≃ₐ[intO k] intO E :=
    { toFun := fun z => ⟨σ z.1, hmem σ z.1 z.2⟩
      invFun := fun z => ⟨σ.symm z.1, hmem σ.symm z.1 z.2⟩
      left_inv := fun z => Subtype.ext (σ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (σ.apply_symm_apply z.1)
      map_mul' := fun z w => Subtype.ext (map_mul σ z.1 w.1)
      map_add' := fun z w => Subtype.ext (map_add σ z.1 w.1)
      commutes' := fun a => Subtype.ext (σ.commutes a.1) }
  let j : intO E →ₐ[intO k] E := IsScalarTower.toAlgHom _ _ _
  have hτ : ∀ z, σ (j z) = j (τ z) := fun _ => rfl
  have hσℓ : σ ^ Module.finrank k E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  have hτℓ : τ ^ Module.finrank k E = 1 := by
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    have h := pow_compat j σ τ hτ (Module.finrank k E) z
    rw [hσℓ] at h
    exact h.symm
  have hpos : 0 < Module.finrank k E := Module.finrank_pos
  have hfixed : ∀ z : intO E, τ z = z → z ∈ Set.range (algebraMap (intO k) (intO E)) := by
    intro z hz
    have h1 : σ z.1 = z.1 := congrArg Subtype.val hz
    have hst : σ ∈ MulAction.stabilizer (E ≃ₐ[k] E) z.1 := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h1
    have hall : ∀ ρ : E ≃ₐ[k] E, ρ z.1 = z.1 := by
      intro ρ
      have h2 := (Subgroup.zpowers_le.mpr hst) (hgen ρ)
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h2
    have h3' := (IsGalois.mem_bot_iff_fixed z.1).mpr hall
    rw [IntermediateField.mem_bot] at h3'
    obtain ⟨a, ha⟩ := h3'
    exact ⟨⟨a, (hint a).1 (ha ▸ z.2)⟩, Subtype.ext ha⟩
  have hdual' : ∃ x' y' : Fin (Module.finrank k E) → intO E, ∀ m < Module.finrank k E,
      ∑ i, x' i * (τ ^ m) (y' i) = if m = 0 then 1 else 0 := by
    refine ⟨fun i => ⟨x i, (hxy i).1⟩, fun i => ⟨y i, (hxy i).2⟩, fun m hm => ?_⟩
    have hjinj : Function.Injective j := Subtype.val_injective
    apply hjinj
    rw [map_sum]
    have e1 : ∀ i, j ((⟨x i, (hxy i).1⟩ : intO E) * (τ ^ m) ⟨y i, (hxy i).2⟩) =
        x i * (σ ^ m) (y i) := fun i => by
      rw [map_mul, ← pow_compat j σ τ hτ m]; rfl
    rw [Finset.sum_congr rfl fun i _ => e1 i, hdual m hm]
    split_ifs <;> simp
  have hlift : (γ : Matrix (Fin n) (Fin n) k).charpoly ∈ Polynomial.lifts (intO k).subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).2 (fun i => ⟨⟨_, hγ.1 i⟩, rfl⟩)
  obtain ⟨P, hPmap, -, hPm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift (Matrix.charpoly_monic _)
  have hP : P.map (algebraMap (intO k) k) = (γ : Matrix (Fin n) (Fin n) k).charpoly := hPmap
  have hcoef : ((P.coeff 0 : intO k) : k) = (γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0 := by
    rw [← hPmap, coeff_map]; rfl
  have h0 : IsUnit (P.coeff 0) := by
    refine (Valuation.integer.integers (ValuativeRel.valuation k)).isUnit_iff_valuation_eq_one.2 ?_
    show ValuativeRel.valuation k ((P.coeff 0 : intO k) : k) = 1
    rw [hcoef]
    exact hγ.2
  haveI : Module.Finite (intO k) (AdjoinRoot P) := hPm.finite_adjoinRoot
  obtain ⟨s, hs⟩ := h3 (intO k) (intO E) (AdjoinRoot P) (Module.finrank k E) τ hpos hτℓ hfixed
    hdual' (isUnit_root P h0).unit
  exact exists_norm_eval j σ τ hτ (intO E) (fun z => z.2) γ P hP s hs
end GlobalTheory.CompanionTheory.UnitNorm
