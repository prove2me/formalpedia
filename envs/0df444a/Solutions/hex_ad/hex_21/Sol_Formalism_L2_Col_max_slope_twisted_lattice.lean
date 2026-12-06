-- Prove2me | solution 1 for Formalism.L2.Col.max_slope_twisted_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:45:11.546397+00:00
-- url     : https://prove2.me/submissions/89ee0709-32ec-428d-8733-34964bda686d

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_b5.hex_e5.Thm_Formalism_HN_slope_inequality_mean
import Theorems.hex_d8.hex_2d.Thm_Formalism_L2_Col_cfMap_injective
import Theorems.hex_14.hex_d1.Thm_Formalism_L2_Col_coefficient_map_height_bound
import Theorems.hex_94.hex_7d.Thm_Formalism_L2_Col_coefficient_map_mem_twisted
import Theorems.hex_f6.hex_2c.Thm_Formalism_L2_Col_formH_spec
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_Col_isLattice_ne_bot
import Theorems.hex_59.hex_a5.Thm_Formalism_L2_Col_max_slope_orthogonal_neg_log
import Theorems.hex_a2.hex_59.Thm_Formalism_L2_Col_monD_det
import Theorems.hex_65.hex_e4.Thm_Formalism_L2_Col_monH_frameOK
import Theorems.hex_fa.hex_ec.Thm_Formalism_L2_Col_monH_norm_single
import Theorems.hex_ea.hex_75.Thm_Formalism_L2_Col_monH_orth
import Theorems.hex_c4.hex_54.Thm_Formalism_L2_Col_tensor_pairing_pos_def
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_ce.hex_ab.Thm_Formalism_LFunctionChainParameters_LLcv_ideal_scaling_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
theorem solution (hS : FockSubNorm) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ))
    (g : ι → GL (Fin n) K)
    (hg : ∀ τ, ∀ x ∈ M τ, ∀ a, ((g τ : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈ (1 : Submodule (𝓞 K) K))
    (hpos : ∀ v τ, 0 < gN K g v τ)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI0 : I ≠ 0) (hI : (I : Submodule (𝓞 K) K) = twId lam M)
    (c0 : ℝ) (hc0 : 0 < c0) (hc : ∀ m, c0 ≤ monW lam m) :
    (tenH K lam M).muMax ≤ -Real.log c0 - 2 * Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ K : ℝ)
      + ∑ τ, (dW (lam τ) : ℝ) * ((1 / (nPl K : ℝ)) * ∑ v, Real.log (gN K g v τ)) := by
  have hΔ : Submodule.IsLattice K (delK lam M) := (nabDelLattice K ι n lam M hM).2
  have hA0 : delK lam M ≠ ⊥ := isLattice_ne_bot hΔ
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA0
  have hinj := cfMap_injective lam g
  have hφx0 : cfMap lam g x0 ≠ 0 := fun h => hx00 (hinj (by rw [h, map_zero]))
  have hne : cfMap lam g ≠ 0 := fun h => hφx0 (by rw [h]; rfl)
  have hNE : Nonempty (MonI lam) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact hφx0 (funext fun m => hE.elim m)
  have hX : ∀ v, IsUnit ((tenH K lam M).X v).det :=
    (formH_spec (bVV K lam) (pairK lam fun _ => 1) (tensor_pairing_pos_def K lam) (delK lam M)).1
  have hX' : ∀ v : InfinitePlace K, IsUnit ((monD lam)⁻¹).det := fun _ => Matrix.isUnit_nonsing_inv_det _ (monD_det lam)
  set L0 : Submodule (𝓞 K) (MonI lam → K) := ⨆ m : MonI lam, Submodule.span (𝓞 K) ({Pi.single m 1} : Set (MonI lam → K)) with hL0
  have hL0fg : L0.FG := by
    have : L0 = ⨆ m ∈ (Finset.univ : Finset (MonI lam)), Submodule.span (𝓞 K) ({Pi.single m 1} : Set (MonI lam → K)) := by simp [hL0]
    rw [this]
    exact Submodule.fg_biSup _ _ fun m _ => Submodule.fg_span (Set.finite_singleton _)
  have hsingle : ∀ m : MonI lam, (Pi.single m 1 : MonI lam → K) ∈ L0 := fun m =>
    (le_iSup (fun m : MonI lam => Submodule.span (𝓞 K) ({Pi.single m 1} : Set (MonI lam → K))) m) (Submodule.mem_span_singleton_self _)
  have hsne : ∀ m : MonI lam, (Pi.single m 1 : MonI lam → K) ≠ 0 := fun m h => by
    have := congrFun h m
    simp at this
  have hL00 : L0 ≠ ⊥ := fun h => by
    obtain ⟨m⟩ := hNE
    have := hsingle m
    rw [h, Submodule.mem_bot] at this
    exact hsne m this
  have hF3 : muMaxDef (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) L0 ≤ -Real.log c0 :=
    max_slope_orthogonal_neg_log (monH K lam L0) (monH_frameOK K lam L0) (fun m : MonI lam => (Pi.single m 1 : MonI lam → K)) hsne
      (fun m m' h v => monH_orth K lam v m m' h) c0 hc0 (fun m v => by
        have := monH_norm_single K lam v m
        exact (hc m).trans (le_of_eq this.symm))
  obtain ⟨hBfg, -, hBmax, -⟩ := Formalism.LFunctionChainParameters.LLcv.ideal_scaling_holds K (MonI lam → K) (MonI lam) (Pi.basisFun K (MonI lam))
    (fun _ => (monD lam)⁻¹) hX' I hI0 L0 hL0fg hL00
  have hle : (delK lam M).map ((cfMap lam g).restrictScalars (𝓞 K)) ≤ idealSmul (I : Submodule (𝓞 K) K) L0 := by
    rintro _ ⟨x, hx, rfl⟩
    have e : (cfMap lam g).restrictScalars (𝓞 K) x = ∑ m, cfMap lam g x m • (Pi.single m 1 : MonI lam → K) := by
      funext m'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine sum_mem fun m _ => Submodule.subset_span ⟨_, ?_, _, hsingle m, rfl⟩
    rw [hI]
    exact coefficient_map_mem_twisted lam M g hg x hx m
  have hmap0 : (delK lam M).map ((cfMap lam g).restrictScalars (𝓞 K)) ≠ ⊥ := fun h => by
    have : (cfMap lam g).restrictScalars (𝓞 K) x0 ∈ (delK lam M).map ((cfMap lam g).restrictScalars (𝓞 K)) := ⟨x0, hx0, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hφx0 this
  have hSI := ((slope_inequality_mean K (VV K lam) (VVIdx lam) (MonI lam → K) (MonI lam) (tenH K lam M).b (tenH K lam M).X
    (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) hX hX' (cfMap lam g) (delK lam M) hΔ.fg hmap0).2
      (idealSmul (I : Submodule (𝓞 K) K) L0) hBfg hle).2 hinj.injOn
  have hH := coefficient_map_height_bound K lam hS g M hne hpos
  show muMaxDef (tenH K lam M).b (tenH K lam M).X (delK lam M) ≤ _
  rw [hBmax] at hSI
  linarith
