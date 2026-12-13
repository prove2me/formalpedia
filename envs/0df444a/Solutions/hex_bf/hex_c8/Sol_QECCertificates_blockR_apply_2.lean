-- Prove2me | solution 2 for QECCertificates.blockR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.033108+00:00
-- url     : https://prove2.me/submissions/c925ed13-0be5-42e1-99ec-bf57249afe62

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_d1.hex_0c.Def_LeanPool_QECCertificates_GF2_HGPCompression
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {r₁ n₁ r₂ n₂ : ℕ}
theorem solution (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (s : Fin r₁) (t : Fin r₂) : blockR v s t = v (Sum.inr (s, t)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold blockR; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
