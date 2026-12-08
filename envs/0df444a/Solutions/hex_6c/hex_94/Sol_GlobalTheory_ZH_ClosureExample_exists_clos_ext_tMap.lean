-- Prove2me | solution 1 for GlobalTheory.ZH.ClosureExample.exists_clos_ext_tMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:04:02.310467+00:00
-- url     : https://prove2.me/submissions/6bb45919-af73-4cba-b26f-1599161ed413

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTuple
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModel
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsOfIsEE
import Definitions.hex_ad.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOneStatement
import Definitions.hex_48.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosure
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyClosureExtensionAbelianScheme
import Definitions.hex_cd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPoint
import Definitions.hex_c5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosExtTMap
import Theorems.hex_97.hex_6b.Thm_GlobalTheory_ZH_ClosureExample_exists_adm
import Theorems.hex_45.hex_2b.Thm_GlobalTheory_T_exists_theta_system_genus_one
import Theorems.hex_18.hex_1c.Thm_GlobalTheory_ZH_ClosureLifting_nonempty_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_aa.hex_f1.Thm_GlobalTheory_ZH_baseFacts_of_isEE
import Theorems.hex_b3.hex_92.Thm_GlobalTheory_ZH_exists_geoTest_tMap_and_centre
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_ZH_exists_isEE_of_adm
import Theorems.hex_4d.hex_88.Thm_GlobalTheory_ZH_nonempty_clos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ClosureExample
namespace GlobalTheory.ZH.ClosureExample
theorem _root_.solution : GlobalTheory.UT.LL → ∃ (o Ω : Type) (_ : CommRing o) (_ : Field Ω) (_ : Algebra o Ω) (_ : ArithBase o Ω) (S : ThetaSys o Ω) (ρ : S.Real), S.g = 1 ∧ S.Big ∧ (S.HasTests → ρ.HasGeo → ∃ (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE ∧ ∃ Q : Clos ρ M U₀ EE, Nonempty Q.Ext ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p) (t : ρ.GeoTest p y₀) (c : Q.Fac y t.u), Nonempty (Q.TMap t c)) := by
  intro hL
  obtain ⟨o, Ω, _, _, _, _, S, hg, hbig, ⟨ρ⟩⟩ := GlobalTheory.T.exists_theta_system_genus_one hL.1 hL.2.1
  refine ⟨o, Ω, _, _, _, ‹_›, S, ρ, hg, hbig, fun hT hG => ?_⟩
  obtain ⟨M, U₀, hA⟩ := exists_adm o Ω S
  obtain ⟨EE, hE, -⟩ := GlobalTheory.ZH.exists_isEE_of_adm o Ω S M U₀ hT hA
  have hB := GlobalTheory.ZH.baseFacts_of_isEE o Ω S M U₀ EE hT hA.1 hE
  obtain ⟨Q⟩ := GlobalTheory.ZH.nonempty_clos hL o Ω S ρ M U₀ EE hB
  obtain ⟨h1, h2⟩ := GlobalTheory.ZH.exists_geoTest_tMap_and_centre hL o Ω S ρ M U₀ EE hB Q hbig hG
  have := hB.jac
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := M.Z) (Z := Set.univ) ⟨genericPoint M.Z, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨p, hp, y, hy⟩ := h2 z hz
  obtain ⟨y₀, t, c, hc⟩ := h1 p y hy.2
  exact ⟨M, U₀, EE, hB, Q, GlobalTheory.ZH.ClosureLifting.nonempty_ext hL o Ω S ρ M U₀ EE hB Q, p, hp, y, y₀, t, c, hc⟩
end GlobalTheory.ZH.ClosureExample
