-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.conn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:21.014437+00:00
-- url     : https://prove2.me/submissions/20df5110-7455-40f6-9248-59d4a3eb80cb

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
import Theorems.hex_e5.hex_8a.Thm_CrystallineSemistableComparison_Inj_isU_of_mul
import Theorems.hex_9a.hex_2e.Thm_CrystallineSemistableComparison_Inj_not_isU_zero
import Theorems.hex_b5.hex_f4.Thm_CrystallineSemistableComparison_Inj_mem_of_mul_isU
import Theorems.hex_8d.hex_8e.Thm_P2M_CrystallineSemistableComparison_Inj_isU___b356a19bfdcb
import Theorems.hex_38.hex_db.Thm_CrystallineSemistableComparison_Inj_isU_sum
import Theorems.hex_83.hex_74.Thm_CrystallineSemistableComparison_Inj_key
import Theorems.hex_c7.hex_26.Thm_CrystallineSemistableComparison_Inj_coords
import Theorems.hex_31.hex_33.Thm_CrystallineSemistableComparison_Inj_cup_fil
import Theorems.hex_7a.hex_b5.Thm_CrystallineSemistableComparison_Inj_filR_anti
import Theorems.hex_a6.hex_de.Thm_CrystallineSemistableComparison_Inj_filR_zero
import Theorems.hex_6f.hex_bf.Thm_CrystallineSemistableComparison_Inj_wt_basis
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K}
variable {G : Model l K → Prop}
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution (P : Pre G R) (hR : R.Facts) (hE : EtSide G) (M : Model l K) (hM : G M) (d : ℕ) (hc : M.Conn d)
    (n : ℕ) : P.Inj M n ∧ P.Strict M n := by
  obtain ⟨hsub, hdual⟩ := hE.dual M hM d hc
  by_cases hn : 2 * d < n
  · have := hsub n hn
    exact ⟨fun b z _ => funext fun i => absurd (Subsingleton.elim (b i) 0) (b.ne_zero i),
      fun b z _ i => absurd (Subsingleton.elim (b i) 0) (b.ne_zero i)⟩
  replace hn : n ≤ 2 * d := by omega
  obtain ⟨j, hj⟩ : ∃ j, n + j = 2 * d := ⟨2 * d - n, by omega⟩
  obtain ⟨r, g, hg, htr, hspan⟩ := hdual n j hj
  obtain ⟨v, φ, hu⟩ : ∃ (v : M.V (n + j)) (φ : Module.Dual K (HdR M.q (n + j))),
      R.IsU (R.tB ^ d * P.c M (n + j) v φ) := by
    have key : ∀ k, k = 2 * d → ∃ (v : M.V k) (φ : Module.Dual K (HdR M.q k)), R.IsU (R.tB ^ d * P.c M k v φ) := by
      rintro k rfl
      exact P.c1 M hM d hc
    exact key _ hj
  have hfil : ∀ s, R.tB ^ d * P.c M (n + j) (g s) φ ∈ R.P := fun s =>
    P.fil M (n + j) hM d (g s) φ (fun x hx => by rw [P.top M hM d hc (n + j) x hx, map_zero])
  have hv : v ∈ Submodule.span ℚ_[l] (Set.range g) := by rw [hg]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[l]).mp hv
  have e1 : R.tB ^ d * P.c M (n + j) v φ = ∑ s, R.q (a s) * (R.tB ^ d * P.c M (n + j) (g s) φ) := by
    rw [← ha, map_sum, AddMonoidHom.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [P.lin]
    ring
  rw [e1] at hu
  obtain ⟨s0, hs0⟩ := isU_sum hR Finset.univ _ (fun s => R.P.mul_mem (hR.q_mem _) (hfil s)) hu
  have h0 := isU_of_mul (hR.q_mem _) (hfil s0) hs0
  have hall : ∀ s, R.IsU (R.tB ^ d * P.c M (n + j) (g s) φ) := by
    intro s
    obtain ⟨σ, ζ, -, he⟩ := htr s0 s
    have := isU_σ hR σ h0
    rw [map_mul, map_pow, ← P.equi M (n + j) hM σ, he, P.lin] at this
    obtain ⟨u, hu, hut⟩ := hR.galois_t_transform σ
    rw [hut, mul_pow] at this
    have e : u ^ d * R.tB ^ d * (R.q ζ * P.c M (n + j) (g s) φ) =
        (u ^ d * R.q ζ) * (R.tB ^ d * P.c M (n + j) (g s) φ) := by ring
    rw [e] at this
    exact isU_of_mul (R.P.mul_mem (R.P.pow_mem hu.1 _) (hR.q_mem _)) (hfil s) this
  have hne : ∀ s, P.c M (n + j) (g s) φ ≠ 0 := by
    intro s h
    have := hall s
    rw [h, mul_zero] at this
    exact not_isU_zero this
  obtain ⟨hfin_i, htop_i⟩ := P.fin M hM n
  obtain ⟨hfin_j, htop_j⟩ := P.fin M hM j
  have := hfin_i
  have := hfin_j
  obtain ⟨m, β, w, hβ⟩ := wt_basis (K := K) (FilR M.q n) (filR_anti M.q n) (filR_zero M.q n) (n + 1) htop_i
  obtain ⟨m', β', w', hβ'⟩ := wt_basis (K := K) (FilR M.q j) (filR_anti M.q j) (filR_zero M.q j) (j + 1) htop_j
  refine ⟨fun {a'} b z hz => ?_, fun {a'} b z hz => ?_⟩
  · funext k
    refine coords _ hspan (fun x => x = 0) rfl (fun x y hx hy => by rw [hx, hy, add_zero])
      (fun c x hx => by rw [hx, mul_zero]) b z ?_ k
    rintro f ⟨s, y, hf⟩
    have e := key P M hM b z (g s) y f hf β β' φ
    simp only [hz, zero_mul, Finset.sum_const_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (hne s)
  · refine coords _ hspan (fun x => x ∈ R.P) R.P.zero_mem (fun x y hx hy => R.P.add_mem hx hy)
      (fun c x hx => R.P.mul_mem (hR.q_mem c) hx) b z ?_
    rintro f ⟨s, y, hf⟩
    have e := key P M hM b z (g s) y f hf β β' φ
    have hp := cup_fil R.P R.tB hR.t_mem R.o hR.o_mem (FilR M.q n) (FilR M.q j) (FilR M.q (n + j))
      (P.cupR M n j) (P.cupR_fil M hM n j) d
      (fun e hde x hx => P.top M hM d hc (n + j) x (filR_anti M.q (n + j) (by omega : d + 1 ≤ e) hx))
      β w hβ β' w' hβ' (fun ψ => ∑ k, z k * P.c M n (b k) ψ) (fun r ψ h => hz r ψ h)
      (fun ψ => P.c M j (M.toV j y) ψ) (fun r ψ h => P.fil M j hM r _ ψ h) φ
    rw [← e, mul_comm, mul_assoc, mul_comm (P.c M (n + j) (g s) φ)] at hp
    exact mem_of_mul_isU hp (hall s)
end CrystallineSemistableComparison.Inj
