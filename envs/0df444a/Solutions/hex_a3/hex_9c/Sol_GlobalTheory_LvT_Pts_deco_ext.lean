-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.deco_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:25:21.195126+00:00
-- url     : https://prove2.me/submissions/679ff2e8-a592-4a38-bd24-64a66888714a

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_a9.hex_cf.Thm_GlobalTheory_LvT_Pts_mem_pair_L
import Theorems.hex_cb.hex_0c.Thm_GlobalTheory_GO_UniExt_conjP_involutive
import Theorems.hex_46.hex_9d.Thm_GlobalTheory_GO_UniExt_unimodular_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (h : TAt T ST) {d d' : Deco E n ST ∅} (hd : d.Ok) (hd' : d'.Ok) (ho : AgreeOff ST d.N d'.N)
    (hp : ∀ P, pair (h.unif P) d hd = pair (h.unif P) d' hd') : d = d' := by
  have hP : ∀ P : ST, localization₂ P.1.asIdeal d.N = localization₂ P.1.asIdeal d'.N := fun P => by
    ext x
    rw [← mem_pair_L (h.unif P) d hd, hp P, mem_pair_L]
  refine Deco.ext ?_ (funext fun P => congrArg (fun p => p.1.f) (hp P))
    (funext fun w => absurd w.2 (Finset.notMem_empty _))
  refine (GlobalTheory.GO.UniExt.unimodular_ext E n _ _ hd.lat hd.uni hd'.lat hd'.uni).2 fun w => ?_
  by_cases hw : OffT ST w
  · exact Or.inl (ho w hw)
  · obtain ⟨P, hP'⟩ := not_forall.1 hw
    by_cases h1 : w = P.1
    · subst h1; exact Or.inl (hP P)
    · have h2 : w = conjPrime₂ P.1 := by
        by_contra h2; exact hP' ⟨h1, h2⟩
      subst h2
      have h3 : ∀ Q : HeightOneSpectrum (𝓞 E), Q = P.1 → localization₂ Q.asIdeal d.N = localization₂ Q.asIdeal d'.N := by
        rintro _ rfl; exact hP P
      exact Or.inr (h3 _ (GlobalTheory.GO.UniExt.conjP_involutive P.1))
end GlobalTheory.LvT.Pts
