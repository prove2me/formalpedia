-- Prove2me | solution 1 for GlobalTheory.PstLine.wdFun_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:09:14.458884+00:00
-- url     : https://prove2.me/submissions/d28cf76e-1891-4205-8d12-8f6c09c87ec9

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
import Theorems.hex_35.hex_4f.Thm_GlobalTheory_PstLine_wdFun_mk
import Theorems.hex_16.hex_d5.Thm_GlobalTheory_PstLine_sum_dMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {K L L' : FinExt l}
  {V V' : Type} [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V]
  [AddCommGroup V'] [Module ↥L'.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥L'.1 V']
  {f : V →ₗ[ℚ_[l]] V'} {ρ : Representation ↥L.1 ↥(GK K) V} {ρ' : Representation ↥L'.1 ↥(GK K) V'}
variable {hL : L.1 ≤ L'.1} (hm : IsMor hL f ρ ρ')
variable {n : ℕ} {e : Fin n → ↥L'.1} {A : Fin n → V' →ₗ[ℚ_[l]] V}
variable (he : ∀ g x, f (ρ g x) = ρ' g (f x)) (hA : ∀ i g y, A i (ρ' g y) = ρ g (A i y))
  (hs : ∀ y, ∑ i, e i • f (A i y) = y)
include hA hs
namespace GlobalTheory.PstLine
theorem _root_.solution : Function.Surjective (wdFun P ι hm) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_wdMk P ι ρ', Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have e1 : wdMk P ι ρ' x = ∑ i, ι (e i : Om l) • wdFun P ι hm (wdMk P ι ρ (dMap P (hA i) x)) :=
    calc wdMk P ι ρ' x = wdMkHom P ι ρ' (∑ i, e i • dMap P hm.equiv (dMap P (hA i) x)) := by
          rw [sum_dMap P hm.equiv hA hs]; rfl
      _ = ∑ i, wdMkHom P ι ρ' (e i • dMap P hm.equiv (dMap P (hA i) x)) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by
          show wdMk P ι ρ' _ = _
          rw [wdMk_smul, wdFun_mk]
  rw [SetLike.mem_coe, e1]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨_, rfl⟩
end GlobalTheory.PstLine
