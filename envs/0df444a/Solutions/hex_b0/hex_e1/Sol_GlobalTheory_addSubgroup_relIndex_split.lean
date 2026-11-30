-- Prove2me | solution 1 for GlobalTheory.addSubgroup_relIndex_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:42:44.822911+00:00
-- url     : https://prove2.me/submissions/acc57b21-b568-436b-bf88-630d97cdd7e6

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (a b : AddSubgroup M) (hab : a ≤ b) :
    a.relIndex b = (a.map g).relIndex (b.map g) * (a ⊓ g.ker).relIndex (b ⊓ g.ker) := by
  set m : AddSubgroup M := a ⊔ (b ⊓ g.ker) with hm
  have ham : a ≤ m := le_sup_left
  have hmb : m ≤ b := sup_le hab inf_le_left
  have hmeq : m = b ⊓ (a.map g).comap g := by
    ext x
    simp only [hm, AddSubgroup.mem_sup, AddSubgroup.mem_inf, AddSubgroup.mem_comap,
      AddSubgroup.mem_map, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, hy, z, ⟨hzb, hzk⟩, rfl⟩
      exact ⟨b.add_mem (hab hy) hzb, y, hy, by simp [hzk]⟩
    · rintro ⟨hxb, y, hy, hyx⟩
      refine ⟨y, hy, x - y, ⟨b.sub_mem hxb (hab hy), by simp [hyx]⟩, by abel⟩
  have h1 : m.relIndex b = (a.map g).relIndex (b.map g) := by
    rw [hmeq, inf_comm, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_comap]
  have h2 : a.relIndex m = (a ⊓ g.ker).relIndex (b ⊓ g.ker) := by
    rw [hm, sup_comm, AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right,
      ← AddSubgroup.inf_relIndex_right (a ⊓ g.ker)]
    congr 1
    ext x
    simp only [AddSubgroup.mem_inf]
    constructor
    · rintro ⟨ha, hb, hk⟩; exact ⟨⟨ha, hk⟩, hb, hk⟩
    · rintro ⟨⟨ha, hk⟩, hb, -⟩; exact ⟨ha, hb, hk⟩
  have h3 := AddSubgroup.relIndex_mul_relIndex a m b ham hmb
  rw [h1, h2] at h3
  rw [← h3, mul_comm]
end GlobalTheory
