-- Prove2me | solution 3 for NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:16.093509+00:00
-- url     : https://prove2.me/submissions/782bbccf-64e9-4db0-8486-e797889773a4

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
