-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.invConst_mem_homConstSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:07:52.848556+00:00
-- url     : https://prove2.me/submissions/fd45c055-698a-471e-a033-a03fee12f92e

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom
import Theorems.hex_f5.hex_5d.Thm_GroundTheory_Global_mem_homConstSet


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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
  {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (φ : Isogeny E E') : invConst φ ∈ homConstSet E E' :=
  mem_homConstSet.2 ⟨φ.toHom, homConst_toHom φ⟩
end GroundTheory.Global.Elliptic
