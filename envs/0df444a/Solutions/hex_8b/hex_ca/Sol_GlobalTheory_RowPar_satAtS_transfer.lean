-- Prove2me | solution 1 for GlobalTheory.RowPar.satAtS_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:13:35.093177+00:00
-- url     : https://prove2.me/submissions/b305c23b-131b-4e34-8f99-3d72a46eac41

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetAutSelfNaut
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeAlgebraCompUnitaryGroupAntidiagTransportMemStatement
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIffStatement
import Definitions.hex_ae.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitarySatakeInvariantAntidiagTransportStatement
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertHeckeOperatorIndepOfInertDatumStatement
import Definitions.hex_b5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactorStatement
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtAdicCompletion
import Theorems.hex_8f.hex_da.Thm_Formalism_UG_P_fSatake_borel_diag_inv
import Theorems.hex_a0.hex_94.Thm_Formalism_UG_P_fSatake_borel_diag_mul
import Theorems.hex_41.hex_ce.Thm_Formalism_UG_P_fSatake_borel_inv
import Theorems.hex_18.hex_f3.Thm_Formalism_UG_P_fSatake_borel_mul
import Theorems.hex_a9.hex_a8.Thm_Formalism_UG_P_fSatake_borel_tMat
import Theorems.hex_65.hex_29.Thm_GlobalTheory_SatInd_cosetT_guMap_mem_KU
import Theorems.hex_0e.hex_e2.Thm_GlobalTheory_SatInd_cosetT_tMat_map
import Theorems.hex_65.hex_68.Thm_GlobalTheory_SatInd_cosetT_tMat_mul
import Theorems.hex_72.hex_12.Thm_GlobalTheory_SatInd_cosetT_tMat_unit
import Theorems.hex_fe.hex_d8.Thm_GlobalTheory_SatInd_cosetT_unit
import Theorems.hex_21.hex_4f.Thm_GlobalTheory_SatInd_gEquiv_comm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_SatInd_gEquiv_intL
import Theorems.hex_f3.hex_aa.Thm_GlobalTheory_SatInd_guMap_val
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_T_heckeAlgebra_comp_unitaryGroupAntidiagTransport_mem
import Theorems.hex_52.hex_d6.Thm_GlobalTheory_T_inertHeckeOperator_indep_of_inertDatum
import Theorems.hex_9d.hex_1d.Thm_GlobalTheory_T_unitarySatake_invariant_antidiagTransport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
namespace GlobalTheory.SatInd
section CosetTransport3
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
theorem cosetT_fwd (g : K ≃+* K) {σ σ' : K →+* K} (hg : ∀ x, g (σ x) = σ' (g x))
    (hint : ∀ x, x ∈ intL K ↔ g x ∈ intL K) (ϖ ϖ' : K) (q q' n m : ℕ)
    (hU : IsUnramInv ϖ σ q) (hU' : IsUnramInv ϖ' σ' q') (hm : 2 * m ≤ n) (a : Fin m → ℤ)
    (y : GU σ n)
    (h : ∃ u : GU σ n, IsUnipU u ∧ ∃ k ∈ KU σ n,
      ((y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        tMat ϖ n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    ∃ u : GU σ' n, IsUnipU u ∧ ∃ k ∈ KU σ' n,
      ((guMap g hg n y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        tMat ϖ' n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨u₁, hu₁, k, hk, hy⟩ := h
  have hϖ'0 : ϖ' ≠ 0 := by
    intro h0; have := hU'.2.2.2.1; rw [h0, Valuation.map_zero] at this
    exact absurd this WithZero.zero_ne_coe
  have hcv : Valued.v (g ϖ * ϖ'⁻¹) = 1 := cosetT_unit g hint hU.2.2.2.1 hU'.2.2.2.1
  have hcσ : σ' (g ϖ * ϖ'⁻¹) = g ϖ * ϖ'⁻¹ := by
    rw [map_mul, map_inv₀, ← hg, hU.2.2.1, hU'.2.2.1]
  obtain ⟨t, ht, htK⟩ := cosetT_tMat_unit hcσ hcv hm a
  have hgϖ : g ϖ = ϖ' * (g ϖ * ϖ'⁻¹) := by field_simp
  have hmap : ∀ M N : Matrix (Fin n) (Fin n) K, (M * N).map g = M.map g * N.map g :=
    fun M N => Matrix.map_mul (f := (g : K →+* K))
  have htm : (tMat ϖ n m a).map g = tMat (g ϖ) n m a := cosetT_tMat_map (g : K →+* K) ϖ n m a
  have hgu : IsBorelU (guMap g hg n u₁) := fun i j hij => by
    rw [guMap_val, Matrix.map_apply, hu₁.1 i j hij, map_zero]
  have htb : IsBorelU t := fSatake_borel_tMat ht
  refine ⟨t * guMap g hg n u₁ * t⁻¹,
    ⟨fSatake_borel_mul (fSatake_borel_mul htb hgu) (fSatake_borel_inv htb), fun i => ?_⟩,
    t * guMap g hg n k, mul_mem htK (cosetT_guMap_mem_KU g hg hint hk), ?_⟩
  · rw [fSatake_borel_diag_mul (fSatake_borel_mul htb hgu) (fSatake_borel_inv htb),
      fSatake_borel_diag_mul htb hgu, guMap_val, Matrix.map_apply, hu₁.2 i, map_one, mul_one,
      mul_comm]
    exact fSatake_borel_diag_inv htb i
  · have e : t * guMap g hg n u₁ * t⁻¹ * (t * guMap g hg n k) =
        t * guMap g hg n u₁ * guMap g hg n k := by group
    rw [Matrix.mul_assoc (tMat ϖ' n m a), ← Units.val_mul, ← Subgroup.coe_mul, e, guMap_val, hy,
      hmap, hmap, htm, hgϖ, cosetT_tMat_mul, ← ht]
    simp only [Subgroup.coe_mul, Units.val_mul, guMap_val, Matrix.mul_assoc]
end CosetTransport3
end GlobalTheory.SatInd
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
namespace GlobalTheory.SatInd
section CosetTransport3
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
theorem cosetT_iff : ∀ {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] (g : K ≃+* K) {σ σ' : K →+* K} (hg : ∀ x, g (σ x) = σ' (g x)), (∀ x, x ∈ intL K ↔ g x ∈ intL K) → ∀ (ϖ ϖ' : K) (q q' n m : ℕ), IsUnramInv ϖ σ q → IsUnramInv ϖ' σ' q' → 2 * m ≤ n → ∀ (a : Fin m → ℤ) (y : GU σ n), (∃ u : GU σ n, IsUnipU u ∧ ∃ k ∈ KU σ n, ((y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = tMat ϖ n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ↔ (∃ u : GU σ' n, IsUnipU u ∧ ∃ k ∈ KU σ' n, ((guMap g hg n y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = tMat ϖ' n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  intro K _ _ g σ σ' hg hint ϖ ϖ' q q' n m hU hU' hm a y
  constructor
  · exact cosetT_fwd g hg hint ϖ ϖ' q q' n m hU hU' hm a y
  · intro h
    have hg' : ∀ x, g.symm (σ' x) = σ (g.symm x) := fun x => by
      apply g.injective
      rw [RingEquiv.apply_symm_apply, hg, RingEquiv.apply_symm_apply]
    have hint' : ∀ x, x ∈ intL K ↔ g.symm x ∈ intL K := fun x => by
      rw [hint (g.symm x), RingEquiv.apply_symm_apply]
    have h2 := cosetT_fwd g.symm hg' hint' ϖ' ϖ q' q n m hU' hU hm a (guMap g hg n y) h
    have hyy : guMap g.symm hg' n (guMap g hg n y) = y := by
      apply Subtype.ext
      apply Units.ext
      rw [guMap_val, guMap_val]
      ext i j
      simp
    rwa [hyy] at h2
end CosetTransport3
end GlobalTheory.SatInd
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryTorus_unipotent_coset_transport_iff : ∀ {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] (g : K ≃+* K) {σ σ' : K →+* K} (hg : ∀ x, g (σ x) = σ' (g x)), (∀ x, x ∈ intL K ↔ g x ∈ intL K) → ∀ (ϖ ϖ' : K) (q q' n m : ℕ), IsUnramInv ϖ σ q → IsUnramInv ϖ' σ' q' → 2 * m ≤ n → ∀ (a : Fin m → ℤ) (y : GU σ n), (∃ u : GU σ n, IsUnipU u ∧ ∃ k ∈ KU σ n, ((y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = tMat ϖ n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ↔ (∃ u : GU σ' n, IsUnipU u ∧ ∃ k ∈ KU σ' n, ((guMap g hg n y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = tMat ϖ' n m a * ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  first | exact @GlobalTheory.SatInd.cosetT_iff | exact GlobalTheory.SatInd.cosetT_iff | (intros; apply GlobalTheory.SatInd.cosetT_iff <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.RowPar
section Sat
open Formalism.UG GlobalTheory.SatInd
theorem satAtS_indep {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ (GAf L n → W)) {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}
    (Dv Dv' : InertDatum L n v w) (α : Fin (n / 2) → ℂ) (hs : NG.SatAtS S Dv α) : NG.SatAtS S Dv' α := by
  obtain ⟨f, hfS, hf0, U, hU, hUv, hH⟩ := hs
  refine ⟨f, hfS, hf0, U, hU, hUv, fun h' hh' => ?_⟩
  have hm : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  rw [GlobalTheory.T.inertHeckeOperator_indep_of_inertDatum L n v w Dv Dv' U _ h' hh'.1 f,
    hH _ (GlobalTheory.T.heckeAlgebra_comp_unitaryGroupAntidiagTransport_mem (gEquiv Dv Dv') (gEquiv_comm Dv Dv') (gEquiv_intL Dv Dv') n h' hh'),
    GlobalTheory.T.unitarySatake_invariant_antidiagTransport (gEquiv Dv Dv') (gEquiv_comm Dv Dv') (gEquiv_intL Dv Dv') Dv.ϖ Dv'.ϖ _ n (n / 2) h' hh'.1
      (GlobalTheory.T.unitaryTorus_unipotent_coset_transport_iff (gEquiv Dv Dv') (gEquiv_comm Dv Dv') (gEquiv_intL Dv Dv') Dv.ϖ Dv'.ϖ _ _ n (n / 2)
        Dv.unram Dv'.unram hm)]
end Sat
end GlobalTheory.RowPar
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.RowPar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (S : Submodule ℂ (GAf L n → W)) {w : HeightOneSpectrum (𝓞 L)}
    (v0 v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (Dv0 : InertDatum L n v0 w) (Dv : InertDatum L n v w)
    (hv : v0 = v) (α : Fin (n / 2) → ℂ) (hs : NG.SatAtS S Dv0 α) : NG.SatAtS S Dv α := by
  subst hv
  exact satAtS_indep S Dv0 Dv α hs
