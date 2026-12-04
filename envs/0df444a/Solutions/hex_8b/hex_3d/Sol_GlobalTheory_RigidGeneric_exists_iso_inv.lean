-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_iso_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:32:23.724704+00:00
-- url     : https://prove2.me/submissions/28198eb0-94f9-4a64-9106-596337c51eb1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_45.hex_80.Thm_GlobalTheory_RigidSections_exists_invIso
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {F : X' ⟶ X} {F' : X'' ⟶ X'} {k n m : ℕ}
namespace GlobalTheory.RigidGeneric
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {p : X'' ⟶ X} {g : X'' ⟶ X'} {g' : X' ⟶ X''} (e : g' ≫ g = 𝟙 _)
    (w : LB.Iso (L.pull p) (L'.pull g)) (hw : PGen w) : ∃ v : LB.Iso L' (L.pull (g' ≫ p)), PGen v ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (i : L'.ι), p (g' (r z)) ∈ L.U j → r z ∈ L'.U i →
        Geo.Tor.gw v r z j i = (Geo.Tor.gw w (r ≫ g') z i (fun _ => j))⁻¹ := by
  obtain ⟨v₀, h₀, e₀⟩ := RigidSections.exists_invIso w hw g' e
  let t : LB.Iso (L.pull p) (L.pull p) := ⟨fun q => (L.pull p).g q.1 q.2⟩
  have vt : ∀ (Z : Scheme.{0}) (r : Z ⟶ X'') (z : Z) (j : L.ι) (J : PUnit → L.ι), p (r z) ∈ L.U j →
      r z ∈ (L.pull p).U J → Geo.Tor.gw t r z j J = gm (r ≫ p) z _ (L.g j (J PUnit.unit)) := fun Z r z j J hj hJ =>
    gm_pull_g L p r z (fun _ => j) J (mem_pull.2 hj) hJ
  have ht : PGen t := fun Z r z j j' J J' hj hj' hJ hJ' => by
    rw [vt Z r z j J hj hJ, vt Z r z j' J' hj' hJ', gm_pull_g L p r z J J' hJ hJ',
      ← gm_cocycle hL (r ≫ p) z hj' ((mem_pull (F := p)).1 hJ) ((mem_pull (F := p)).1 hJ'),
      ← gm_cocycle hL (r ≫ p) z hj hj' ((mem_pull (F := p)).1 hJ)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  obtain ⟨v, T⟩ := exists_comp (pull_isLB hL p) t v₀ ht h₀ hL hL'
  refine ⟨v, T.pgen_comp (pull_isLB hL p) ht h₀, fun Z r z j i hj hi => ?_⟩
  rw [T Z r z j (fun _ => j) i hj (mem_pull.2 hj) hi, vt Z (r ≫ g') z j _ hj (mem_pull.2 hj),
    gm_self hL ((r ≫ g') ≫ p) z hj, _root_.one_mul, e₀ Z r z i (fun _ => j) (mem_pull.2 hj) hi]
end GlobalTheory.RigidGeneric
