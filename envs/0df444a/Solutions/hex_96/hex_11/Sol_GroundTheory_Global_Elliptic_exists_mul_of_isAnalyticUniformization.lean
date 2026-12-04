-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_mul_of_isAnalyticUniformization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:44.229597+00:00
-- url     : https://prove2.me/submissions/2c0b68fb-524c-4d82-b400-39e142bd5854

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_a6.hex_dd.Thm_GroundTheory_Global_Elliptic_exists_eq_some_ptX_ptY
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_43.hex_11.Thm_GroundTheory_Global_Elliptic_eq_of_eventuallyEq_codiscrete
import Theorems.hex_8e.hex_d8.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_mul_add
import Theorems.hex_cd.hex_6a.Thm_GroundTheory_Global_Elliptic_Torus_mk_eq_mk_iff
import Theorems.hex_56.hex_ba.Thm_GroundTheory_Global_Elliptic_nonempty_of_mem_codiscrete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {L L' : PeriodPair}
    {g : ℂ →+ (weierstrassCurve L').toAffine.Point} (hg : IsAnalyticUniformization L.lattice g) :
    ∃ α : ℂ, α ≠ 0 ∧ (∀ z, z ∈ L.lattice ↔ α * z ∈ L'.lattice) ∧ ∀ z, g z = toPoint L' (α * z) := by
  obtain ⟨α, c, hα, hX, hY⟩ := hg.exists_mul_add
  have good : ∀ z, z ∉ L.lattice → α * z + c ∉ L'.lattice → g z = toPoint L' (α * z + c) := by
    intro z hz hz'
    obtain ⟨hn, e⟩ := exists_eq_some_ptX_ptY (fun h0 ↦ hz ((hg.map_eq_zero_iff z).1 h0))
    obtain ⟨hXa, hYa⟩ := hg.analyticAt_ptX_ptY hz
    have haff : ContinuousAt (fun w ↦ α * w + c) z := by fun_prop
    have hx : ptX (g z) = ℘[L'] (α * z + c) := eq_of_eventuallyEq_codiscrete hX hXa.continuousAt
      ((L'.analyticOnNhd_weierstrassP _ hz').continuousAt.comp_of_eq haff rfl)
    have hy : ptY (g z) = ℘'[L'] (α * z + c) / 2 := eq_of_eventuallyEq_codiscrete hY hYa.continuousAt
      (((L'.analyticOnNhd_derivWeierstrassP _ hz').continuousAt.comp_of_eq haff rfl).div_const 2)
    rw [e, toPoint_of_notMem hz']
    exact point_some_congr hx hy
  have hG : ∀ᶠ w in codiscrete ℂ, w ∉ L.lattice ∧ α * w + c ∉ L'.lattice :=
    (eventually_notMem_lattice L).and (eventually_affine (eventually_notMem_lattice L') hα c)
  have all : ∀ z, g z = toPoint L' (α * z + 2 * c) := by
    intro z
    obtain ⟨w, ⟨hw1, hw2⟩, hw3, hw4⟩ :=
      nonempty_of_mem_codiscrete (hG.and (eventually_affine hG (neg_ne_zero.2 one_ne_zero) z))
    have e : z = w + (-1 * w + z) := by ring
    rw [e, map_add, good w hw1 hw2, good _ hw3 hw4, ← toPoint_add]
    congr 1
    ring
  obtain ⟨w, hw1, hw2⟩ := nonempty_of_mem_codiscrete hG
  have hc : c ∈ L'.lattice := by
    have e := (good w hw1 hw2).symm.trans (all w)
    have := torusToPoint_injective (L := L') (a₁ := Torus.mk L' _) (a₂ := Torus.mk L' _) e
    rw [Torus.mk_eq_mk_iff] at this
    convert neg_mem this using 1
    ring
  have all' : ∀ z, g z = toPoint L' (α * z) := fun z ↦ by
    rw [all z, toPoint_add_mem (by rw [two_mul]; exact add_mem hc hc)]
  refine ⟨α, hα, fun z ↦ ?_, all'⟩
  rw [← hg.map_eq_zero_iff, all', toPoint_eq_zero_iff]
end GroundTheory.Global.Elliptic
