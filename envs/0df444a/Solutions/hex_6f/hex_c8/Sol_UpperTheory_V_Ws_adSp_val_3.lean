-- Prove2me | solution 3 for UpperTheory.V.Ws.adSp_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:45.936493+00:00
-- url     : https://prove2.me/submissions/6999e3b6-a1c1-40bf-ba23-c057689da124

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Γ k : Type} [Group Γ] [CommRing k]
theorem solution (r : Γ →* M4 k) (h : ∀ g, ∃ ν, IsGSp ν (r g)) (s : Γ) (Y : sp4 k) :
    (adSp r h s Y).1 = r s * Y.1 * r s⁻¹ := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold adSp; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
