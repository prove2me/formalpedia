-- Prove2me | solution 1 for LateralTheory.Q.SRelT.gen_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:51.81913+00:00
-- url     : https://prove2.me/submissions/c70626a7-0ef7-4205-86d0-c90e00c8ae27

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_b3.hex_14.Thm_LateralTheory_Q_SRelT_Gen_mono
import Theorems.hex_6b.hex_00.Thm_LateralTheory_Q_SRelT_step
import Theorems.hex_04.hex_d5.Thm_LateralTheory_Q_SRelT_groupHomology_zero_zmod_trivial_rep_generated_by_one
import Theorems.hex_e3.hex_79.Thm_LateralTheory_Q_SRelT_gen_cyc
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
namespace LateralTheory.Q.SRelT
theorem _root_.solution (r q : ℕ) [NeZero q] (e : ℕ) :
    Gen (groupHomology (Rep.trivial (ZMod r) (Cq q × Cq q) (ZMod r)) (2 * e)) (2 * e + 1) := by
  let p : Cq q × Cq q →* Cq q := MonoidHom.fst _ _
  have hp : Function.Surjective p := Prod.fst_surjective
  have hb : Function.Bijective ((MonoidHom.snd (Cq q) (Cq q)).comp p.ker.subtype) := by
    constructor
    · intro x y h
      exact Subtype.ext (Prod.ext (Eq.trans x.2 (Eq.symm y.2)) h)
    · intro c
      exact ⟨⟨(1, c), rfl⟩, rfl⟩
  induction e with
  | zero => exact groupHomology_zero_zmod_trivial_rep_generated_by_one r _
  | succ e ih =>
    exact ((step (ZMod r) p hp).2 (2 * e) 1 1 _ (gen_cyc r _ hb _) (gen_cyc r _ hb _) ih).mono (by omega)
end LateralTheory.Q.SRelT
