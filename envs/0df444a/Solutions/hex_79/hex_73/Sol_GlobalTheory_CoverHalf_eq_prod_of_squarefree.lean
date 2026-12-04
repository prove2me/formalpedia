-- Prove2me | solution 1 for GlobalTheory.CoverHalf.eq_prod_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:31:37.899897+00:00
-- url     : https://prove2.me/submissions/28bac23f-8f98-448a-84b3-155bae8a6d70

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoverHalf
theorem _root_.solution {S : Type} [CommRing S] [IsDedekindDomain S] {I : Ideal S} (hI : Squarefree I)
    (P : Finset (HeightOneSpectrum S)) (hP : ∀ v, v ∈ P ↔ I ≤ v.asIdeal) : I = ∏ v ∈ P, v.asIdeal := by
  classical
  have h0 : I ≠ ⊥ := hI.ne_zero
  have hnd : (normalizedFactors I).Nodup := (squarefree_iff_nodup_normalizedFactors h0).1 hI
  have himg : P.image HeightOneSpectrum.asIdeal = (normalizedFactors I).toFinset := by
    ext J
    rw [Finset.mem_image, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h0]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.isPrime, (hP v).1 hv⟩
    · rintro ⟨hp, hle⟩
      exact ⟨⟨J, hp, fun h => h0 (eq_bot_iff.2 (h ▸ hle))⟩, (hP _).2 hle, rfl⟩
  have h1 : ∏ v ∈ P, v.asIdeal = ∏ J ∈ P.image HeightOneSpectrum.asIdeal, J :=
    (Finset.prod_image (f := fun J => J) (fun a _ b _ h => HeightOneSpectrum.ext h)).symm
  rw [h1, himg, Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val, hnd.dedup,
    Ideal.prod_normalizedFactors_eq_self h0]
end GlobalTheory.CoverHalf
