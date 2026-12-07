-- Prove2me | solution 2 for NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:44:56.798484+00:00
-- url     : https://prove2.me/submissions/19bb7785-4fbd-47f3-88ba-dd0e82eb51bd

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
