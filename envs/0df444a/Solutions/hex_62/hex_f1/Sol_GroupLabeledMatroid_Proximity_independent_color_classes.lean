-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.independent_color_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:29:05.408629+00:00
-- url     : https://prove2.me/submissions/f339f3f1-71e2-4e0a-8cee-8f25812e4ffc

import Definitions.hex_7e.hex_85.Def_GroupLabeledMatroid_Proximity_ContractionFiltration
import Theorems.hex_5e.hex_6b.Thm_GroupLabeledMatroid_Proximity_circuit_base_exchange
import Theorems.hex_21.hex_6d.Thm_GroupLabeledMatroid_Proximity_maximum_cost_circuit
open scoped Pointwise
open GroupLabeledMatroid.Proximity

theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) (hpos : 0 < M.eRank.toNat) (h : G) :
    M.Indep (colorClass M ℓ h : Set E) := by
  classical
  have hsub : (colorClass M ℓ h : Set E) ⊆ M.E := by
    intro x hx
    have hx' : x ∈ colorClass M ℓ h := by exact_mod_cast hx
    unfold colorClass ground at hx'
    simp only [Finset.mem_filter, Set.mem_toFinset] at hx'
    exact hx'.1
  have hcol : ∀ x ∈ colorClass M ℓ h, ℓ x = h := by
    intro x hx
    unfold colorClass at hx
    simp only [Finset.mem_filter] at hx
    exact hx.2
  by_contra hind
  have hdep : M.Dep (colorClass M ℓ h : Set E) := ⟨hind, hsub⟩
  obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
  set Cf : Finset E := C.toFinset with hCf
  have hCfC : (Cf : Set E) = C := by simp [hCf]
  rw [← hCfC] at hC hCsub
  obtain ⟨b, hb, hbmax⟩ := maximum_cost_circuit M ℓ c A B hblock hpos Cf hC
  rw [Finset.mem_inter] at hb
  obtain ⟨a, ha, hbase⟩ := circuit_base_exchange M B Cf hblock.2.1.1 hC b
    (Finset.mem_inter.2 ⟨hb.2, hb.1⟩)
  rw [Finset.mem_sdiff] at ha
  have hla : ℓ a = h := hcol a (by exact_mod_cast hCsub (by exact_mod_cast ha.1))
  have hlb : ℓ b = h := hcol b (by exact_mod_cast hCsub (by exact_mod_cast hb.1))
  have hanot : a ∉ B.erase b := fun h' => ha.2 (Finset.mem_of_mem_erase h')
  have hlab : labelSum ℓ (insert a (B.erase b)) = labelSum ℓ B := by
    unfold labelSum
    rw [Finset.sum_insert hanot, Finset.sum_erase_eq_sub hb.2, hla, hlb]
    abel
  have hcost : costSum c (insert a (B.erase b)) ≤ costSum c B := by
    unfold costSum
    rw [Finset.sum_insert hanot, Finset.sum_erase_eq_sub hb.2]
    have := hbmax a ha.1
    linarith
  obtain ⟨hle, heq⟩ := hblock.2.1.2 _ hbase hlab
  have hEq := heq (le_antisymm hcost hle)
  exact ha.2 (hEq ▸ Finset.mem_insert_self a _)
