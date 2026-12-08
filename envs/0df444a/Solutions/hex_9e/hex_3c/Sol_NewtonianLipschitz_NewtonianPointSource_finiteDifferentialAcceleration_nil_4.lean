-- Prove2me | solution 4 for NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:48.652031+00:00
-- url     : https://prove2.me/submissions/c75637c2-7e57-4d39-a96a-7d5593420326

module
public import Definitions.hex_f7.hex_0f.Def_NewtonianLipschitz_Field
public import Definitions.hex_12.hex_8a.Def_NewtonianLipschitz_FiniteSources
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution
    (t : ℝ) (q : Vec3) :
    NewtonianPointSource.finiteDifferentialAcceleration [] t q = 0 := by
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
  | (try unfold NewtonianPointSource.finiteDifferentialAcceleration; first | rfl | simp_all | ring | omega | grind | aesop)
