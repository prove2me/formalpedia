-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.hasCentChar_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T11:50:23.1475+00:00
-- url     : https://prove2.me/submissions/7657f632-35d3-4e75-9c17-b1742f51bf40

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CG

set_option maxHeartbeats 400000 in
theorem solution (π : CuspSub E a) (ω : HChar E) : (mk π).HasCentChar ω ↔ π.HasCentChar ω := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [CuspSub, HChar, HasCentChar, mk]; done)
  | (simp [CuspSub, HChar, HasCentChar, mk] <;> ring)
  | (unfold CuspSub HChar HasCentChar mk <;> simp)
  | (simp only [CuspSub, HChar, HasCentChar, mk] <;> rfl)
