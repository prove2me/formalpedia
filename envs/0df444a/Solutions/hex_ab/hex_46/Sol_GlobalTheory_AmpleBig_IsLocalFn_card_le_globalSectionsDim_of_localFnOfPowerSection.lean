-- Prove2me | solution 1 for GlobalTheory.AmpleBig.IsLocalFn.card_le_globalSectionsDim_of_localFnOfPowerSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:01:02.672061+00:00
-- url     : https://prove2.me/submissions/1a3ec0e6-f00d-4d5c-b1c3-21e806896d40

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
open GlobalTheory.AmpleBig
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.AmpleBig.IsLocalFn
variable {J : PUnit → L.ι} {V : X.Opens} {h : V ≤ powChart L J} {m n : ℕ} {r r' : Γ(X, V)}
namespace GlobalTheory.AmpleBig.IsLocalFn
theorem _root_.solution {k : Type} [Field k] [Algebra k Γ(X, ⊤)] [Algebra k Γ(X, V)]
    (hk : ∀ c, algebraMap k Γ(X, V) c = resG X le_top (algebraMap k Γ(X, ⊤) c))
    (hfin : Module.Finite k (coh (twist (structureModule X) (lbPow L n)) 0))
    {ι : Type} [Fintype ι] {f : ι → Γ(X, V)} (hf : LinearIndependent k f)
    (a : ∀ i, IsLocalFn h n (f i)) : Fintype.card ι ≤ lbH0 k (lbPow L n) := by
  choose u hu using a
  let E := cohZeroTwistEquiv (lbPow L n)
  let φ : coh (twist (structureModule X) (lbPow L n)) 0 →ₗ[k] Γ(X, V) :=
    { toFun := fun w => resG X h (powFn (E w) J)
      map_add' := fun w w' => by
        rw [map_add E]
        exact map_add (resG X h) (powFn (E w) J) (powFn (E w') J)
      map_smul' := fun c w => by
        rw [← algebraMap_smul Γ(X, ⊤) c w, map_smul, RingHom.id_apply, Algebra.smul_def, hk]
        refine (map_mul (resG X h) (resG X le_top (algebraMap k Γ(X, ⊤) c)) (powFn (E w) J)).trans ?_
        rw [LB.resG_resG] }
  have : LinearIndependent k fun i => E.symm (u i) := by
    refine LinearIndependent.of_comp φ ?_
    convert hf using 1
    funext i
    change resG X h (powFn (E (E.symm (u i))) J) = _
    rw [E.apply_symm_apply, hu]
  exact this.fintype_card_le_finrank
end GlobalTheory.AmpleBig.IsLocalFn
