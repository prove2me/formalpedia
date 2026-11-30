-- Prove2me | solution 1 for GlobalTheory.Mass.Model.finiteClasses_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:43.142167+00:00
-- url     : https://prove2.me/submissions/37db4552-94d1-4715-9775-3e8995c0bee6

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
import Theorems.hex_1b.hex_ca.Thm_GlobalTheory_Mass_Model_isOpen_of_comap
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_85.hex_07.Thm_GlobalTheory_Mass_IsFinProj_map_ratIn
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Mass_existsUnique_isFinProj
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_Mass_finiteClasses_comap
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_Mass_finiteClasses_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mass.Model
theorem _root_.solution {D : D7} (V : HSp D) (hσ : IsCMExt D.host.F D.host.E D.sp.cm.sig)
    (hJ : IsHermND D.sp.cm.sig V.gram) (hd : IsTotDef D.sp.cm.sig V.gram) {K : Subgroup (GA D V)}
    (hc : IsCompact (K : Set (GA D V))) (ho : IsOpen ((K ⊔ GinfC V : Subgroup (GA D V)) : Set (GA D V))) :
    FiniteClasses (GQ V) (K ⊔ GinfC V) := by
  obtain ⟨π, h, -⟩ := existsUnique_isFinProj D.sp.cm.sig V.gram
  have hk : π.ker = GinfC V := by
    ext g
    have hg : HA.mat _ _ _ (π g) = finHom V g := h g
    rw [MonoidHom.mem_ker, GinfC, MonoidHom.mem_ker, ← hg]
    exact ⟨fun e => by rw [e]; rfl, fun e => Subtype.ext e⟩
  rw [← hk, ← Subgroup.comap_map_eq] at ho ⊢
  refine (finiteClasses_comap π (ratIn _ _ _) _ h.surjective h.injOn).2 ?_
  rw [h.map_ratIn]
  exact finiteClasses_unitary hσ hJ hd (hc.image h.continuous) (isOpen_of_comap h ho)
end GlobalTheory.Mass.Model
