-- Prove2me | solution 1 for Erdos910.Rudin.isPreconnected_iInter_of_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:08.713789+00:00
-- url     : https://prove2.me/submissions/dd8afcc6-4d69-4108-ad1f-93b3b32cddda

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
theorem solution {K : ℕ → Set E} (hK : Antitone K)
    (hc : ∀ n, IsCompact (K n)) (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hnt hnt'
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint ((⋂ n, K n) ∩ t) ((⋂ n, K n) ∩ t') := by
    rw [disjoint_iff_inter_eq_empty, ← hne]
    ext x; simp only [mem_inter_iff]; tauto
  have hcl : IsClosed (⋂ n, K n) := isClosed_iInter fun n => (hc n).isClosed
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := normal_separation (hcl.inter ht) (hcl.inter ht') hdisj
  -- some `K n` lies in `U ∪ V`
  have : ∃ n, K n ⊆ U ∪ V := by
    by_contra h
    push Not at h
    have hne' : ∀ n, (K n \ (U ∪ V)).Nonempty := fun n => by
      obtain ⟨x, hx, hx'⟩ := not_subset.1 (h n); exact ⟨x, hx, hx'⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K n \ (U ∪ V)) (fun n => sdiff_subset_sdiff_left (hK (Nat.le_succ n))) hne'
      ((hc 0).diff (hU.union hV)) (fun n => (hc n).isClosed.sdiff (hU.union hV))
    have hxK : x ∈ ⋂ n, K n := mem_iInter.2 fun n => (mem_iInter.1 hx n).1
    have hxUV : x ∉ U ∪ V := (mem_iInter.1 hx 0).2
    rcases hcov hxK with h | h
    · exact hxUV (Or.inl (hPU ⟨hxK, h⟩))
    · exact hxUV (Or.inr (hQV ⟨hxK, h⟩))
  obtain ⟨n, hn⟩ := this
  obtain ⟨x, hx⟩ := hnt
  obtain ⟨y, hy⟩ := hnt'
  obtain ⟨z, hz, hzU, hzV⟩ := hp n U V hU hV hn ⟨x, mem_iInter.1 hx.1 n, hPU hx⟩
    ⟨y, mem_iInter.1 hy.1 n, hQV hy⟩
  exact hUV.le_bot ⟨hzU, hzV⟩
