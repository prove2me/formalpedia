-- Prove2me | solution 1 for GlobalTheory.Dict.ZLat.exists_even_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:26:04.994344+00:00
-- url     : https://prove2.me/submissions/dd629bd4-d80a-474b-bfd5-1cd2971544c9

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEvenRepsTensorLatticeAndSum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ZLat
open GlobalTheory.SW.TensLat GlobalTheory.SW.TensVac
namespace GlobalTheory.Dict.ZLat
theorem _root_.solution {G : Type} [AddCommGroup G] (A C : AddSubgroup G) {M : ℕ} (hM : Odd M)
    (hA : ∀ a ∈ A, M • a ∈ C) {c : ℕ} (hc : C.relIndex A = c) (h0 : c ≠ 0) :
    ∃ a : Fin c → G, (∀ i, a i ∈ A) ∧ (∀ i i', 2 • a i - 2 • a i' ∈ C → i = i') ∧
      ∀ y ∈ A, ∃ i, y - 2 • a i ∈ C := by
  obtain ⟨k, rfl⟩ := hM
  have hcard : Nat.card (A ⧸ C.addSubgroupOf A) = c := hc
  haveI : Finite (A ⧸ C.addSubgroupOf A) := Nat.finite_of_card_ne_zero (hcard ▸ h0)
  let e := (Finite.equivFinOfCardEq hcard).symm
  have key (x : A) : 2 • ((k + 1) • (x : G)) = x + (2 * k + 1) • (x : G) := by
    rw [smul_smul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, succ_nsmul, add_comm]
  refine ⟨fun i => (k + 1) • ((e i).out : A), fun i => A.nsmul_mem (e i).out.2 _, ?_, ?_⟩
  · intro i i' h
    apply e.injective
    rw [← QuotientAddGroup.out_eq' (e i), ← QuotientAddGroup.out_eq' (e i'), eq_comm,
      QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    rw [key, key] at h
    have := C.add_mem (C.sub_mem h (hA _ (e i).out.2)) (hA _ (e i').out.2)
    convert this using 1
    push_cast
    abel
  · intro y hy
    refine ⟨e.symm (⟨y, hy⟩ : A), ?_⟩
    rw [key, Equiv.apply_symm_apply]
    have h := QuotientAddGroup.out_eq' ((⟨y, hy⟩ : A) : A ⧸ C.addSubgroupOf A)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have := C.sub_mem h (hA _ ((⟨y, hy⟩ : A) : A ⧸ C.addSubgroupOf A).out.2)
    convert this using 1
    push_cast
    abel
end GlobalTheory.Dict.ZLat
