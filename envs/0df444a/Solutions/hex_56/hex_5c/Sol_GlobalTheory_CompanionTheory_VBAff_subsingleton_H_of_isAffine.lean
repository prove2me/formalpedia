-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBAff.subsingleton_H_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:36.796177+00:00
-- url     : https://prove2.me/submissions/13adf2ff-0c25-4c6f-b928-80e46c18e9e8

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_e7.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishes
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_CompanionTheory_VBAff_isQuasicoherent_toMod
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_CompanionTheory_VBAff_cochainEquiv_d
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_d8.hex_02.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_equiv_H
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBAff
open GroundTheory.Arith.SchemeCoh
attribute [local instance] VB.fin
variable {O : Type} [CommRing O] {X : Scheme.{0}} {str : ∀ W : X.Opens, O →+* Γ(X, W)}
  {ι : Type} {U : ι → X.Opens} {K : Cos.{1} O}
namespace GlobalTheory.CompanionTheory.VBAff
theorem _root_.solution [IsAffine X] (hU : iSup U = ⊤)
    (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i)) (V : VB str U K) (p : ℕ) :
    Subsingleton (K.cx.H (p + 1)) := by
  have hq : (toMod U V.κ V.g).IsQuasicoherent := isQuasicoherent_toMod (isCoc V) hU
  obtain ⟨e⟩ := nonempty_cechH_equiv_H.{0, 0} (toMod U V.κ V.g) U hU ha (p + 1)
  have h1 : Subsingleton (Sheaf.H.{0} (modulesAb (toMod U V.κ V.g)) (p + 1)) :=
    (GlobalTheory.coh.toH (toMod U V.κ V.g) (p + 1)).symm.toEquiv.subsingleton
  have h2 := e.toEquiv.subsingleton
  have key : ∀ c : K.cx.H (p + 1), c = 0 := fun c => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx' : K.d (p + 1) x = 0 := hx
    have hσ : d (modulesAb (toMod U V.κ V.g)).obj U (p + 1) (cochainEquiv V (p + 1) x) = 0 := by
      rw [← cochainEquiv_d, hx', map_zero]
    have h3 := Subsingleton.elim (cls _ hσ) 0
    rw [cls_eq_zero_iff] at h3
    obtain ⟨τ, hτ⟩ := h3
    obtain ⟨y, rfl⟩ := (cochainEquiv V p).surjective τ
    rw [← cochainEquiv_d] at hτ
    have h4 := (cochainEquiv V (p + 1)).injective hτ
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨y, h4⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end GlobalTheory.CompanionTheory.VBAff
