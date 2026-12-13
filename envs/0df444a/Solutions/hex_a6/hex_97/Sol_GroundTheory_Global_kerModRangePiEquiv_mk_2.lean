-- Prove2me | solution 2 for GroundTheory.Global.kerModRangePiEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:46:02.400662+00:00
-- url     : https://prove2.me/submissions/99640a27-e8c6-41bd-b272-d109d0c24d62

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.GroupCoh
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
theorem solution {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (F G : (∀ i, A i) →+ (∀ i, A i)) (f g : ∀ i, A i →+ A i) (hF : ∀ x i, F x i = f i (x i))
    (hG : ∀ x i, G x i = g i (x i)) (x : F.ker) (i : ι) :
    kerModRangePiEquiv F G f g hF hG (QuotientAddGroup.mk x : KerModRange F G) i =
      QuotientAddGroup.mk (⟨(x : ∀ i, A i) i, by
        rw [AddMonoidHom.mem_ker, ← hF, AddMonoidHom.mem_ker.1 x.2, Pi.zero_apply]⟩ : (f i).ker) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ker; first | rfl | ring | abel | norm_num | simp_all | grind)
