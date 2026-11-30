-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.box_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:12:14.700955+00:00
-- url     : https://prove2.me/submissions/c69e4f5e-44db-422e-8123-b61fd7ddee3a

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_79.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)} (P : RPG G Gv K)
    (U U' : ∀ v, Subgroup (Gv v)) (S : Finset I) (h1 : ∀ v ∈ S, (U' v).relIndex (U v) ≠ 0) (h2 : ∀ v ∉ S, U v ≤ U' v) :
    (P.box U').relIndex (P.box U) ≠ 0 := by
  classical
  have hC : (⨅ v : S, Subgroup.comap (P.p v) (U' v)).relIndex (P.box U) ≠ 0 := by
    refine Subgroup.relIndex_iInf_ne_zero (fun v => ?_)
    rw [Subgroup.relIndex_comap]
    have hle : Subgroup.map (P.p v) (P.box U) ≤ U v := by
      rw [Subgroup.map_le_iff_le_comap]
      exact iInf_le (fun w => Subgroup.comap (P.p w) (U w)) (v : I)
    refine Subgroup.relIndex_ne_zero_trans (h1 v v.2) ?_
    rw [Subgroup.relIndex_eq_one.mpr hle]
    exact one_ne_zero
  have hX : (⨅ v : S, Subgroup.comap (P.p v) (U' v)) ⊓ P.box U ≤ P.box U' := by
    intro x hx
    rw [Subgroup.mem_inf] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [RPG.box, Subgroup.mem_iInf, Subgroup.mem_comap] at hx1 hx2 ⊢
    intro v
    by_cases hv : v ∈ S
    · exact hx1 ⟨v, hv⟩
    · exact h2 v hv (hx2 v)
  refine Subgroup.relIndex_ne_zero_trans (K := (⨅ v : S, Subgroup.comap (P.p v) (U' v)) ⊓ P.box U) ?_ ?_
  · rw [Subgroup.relIndex_eq_one.mpr hX]
    exact one_ne_zero
  · refine Subgroup.relIndex_inf_ne_zero hC ?_
    rw [Subgroup.relIndex_eq_one.mpr le_rfl]
    exact one_ne_zero
end UpperTheory.V.Z.Sym.Glob
