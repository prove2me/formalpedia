-- Prove2me | solution 1 for Formalism.MainNotions.N.irreducibility_of_theorem_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:05.940073+00:00
-- url     : https://prove2.me/submissions/b61e7916-fc76-4bfd-8cfa-edb9edf9f08c

import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Theorems.hex_a4.hex_dc.Thm_Formalism_MainNotions_N_charpoly_mapRep
import Theorems.hex_e6.hex_37.Thm_Formalism_MainNotions_N_irredOn_fbCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (h33 : Formalism.MainNotions.ArithmeticCylinders.PointsLemma D) (hBN : LitBNIrr (G D.host.E D.nd.Om))
    (hc : GlobalDatumRegularity D) : Formalism.MainNotions.SumRepresentations.At.IrreducibilityParameter D.nd D.naut := by
  intro i σ _ hgood Sig hSig ρ hρ
  obtain ⟨-, hw⟩ := h33 D.ntypes.BB_disj σ hgood (fun k v => (D.ntypes.tg_gen k v).2)
  obtain ⟨hirr, -, hroot⟩ := hw (D.nd.w i)
  obtain ⟨-, hcp⟩ := D.rbar_tie i σ Sig ρ hSig hρ
  refine ⟨?_, ?_⟩
  · refine hBN (D.nd.l i) D.R.r _ _ (fun g => ?_)
      (irredOn_fbCast (D.nd.w_l i) (D.what₂.places.resChar_prime (D.nd.w i)) (D.nd.lPrime i).out _ hirr)
    rw [charpoly_mapRep, charpoly_mapRep]
    exact (hcp g).symm
  · intro k hk v _ hr
    rw [D.ntypes.heckeLoc_gamma_places i k v] at hr
    have hk' : D.what₂.places.resChar (D.nd.w i) ≠ D.host.g k := by rw [D.nd.w_l i]; exact hk
    rw [charpoly_mapRep, ← hcp] at hr
    have hχ : chi1 D.nd i (D.ntypes.tg k v) =
        ((D.nd.chi i 1 (D.ntypes.tg k v) : (D.nd.O i)ˣ) : D.nd.O i) := rfl
    rcases D.ntypes.chiT_tg i k v hk with h | h
    · rw [hχ, hc i k v _ _ hk h] at hr
      exact hroot k hk' v _ _ (Or.inl rfl) (hr.of_map (RingEquiv.injective _))
    · rw [hχ, hc i k v _ _ hk h] at hr
      exact hroot k hk' v _ _ (Or.inr rfl) (hr.of_map (RingEquiv.injective _))
end Formalism.MainNotions.N
