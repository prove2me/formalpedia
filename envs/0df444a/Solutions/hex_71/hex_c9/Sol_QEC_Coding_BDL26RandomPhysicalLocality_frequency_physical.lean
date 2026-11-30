-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPhysicalLocality.frequency_physical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T17:50:14.216514+00:00
-- url     : https://prove2.me/submissions/4749aaff-2ba0-46e1-ad46-f28041549db0

import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_DaviesLocality
import Definitions.hex_a0.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PhysicalLocality
import Theorems.hex_31.hex_83.Thm_QEC_Coding_BDL26RandomPhysicalLocality_region_radius
import Theorems.hex_6e.hex_3b.Thm_QEC_Coding_BDL26RandomPhysicalLocality_region_diameter
import Theorems.hex_0e.hex_5c.Thm_QEC_Coding_BDL26CSSDaviesLocality_frequency_supported
import Theorems.hex_1c.hex_3b.Thm_QEC_Coding_BDL26CSSHamiltonian_region_card_le_fifty
import Theorems.hex_66.hex_83.Thm_QEC_Coding_CSSDaviesLocality_frequency_supported
import Theorems.hex_70.hex_36.Thm_QEC_Coding_CSSDaviesLocality_region_diameter
import Theorems.hex_aa.hex_40.Thm_QEC_Coding_CSSGibbs_hamiltonian_symmetric


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPhysicalLocality
open Classical BDL26FiniteTannerSquare BDL26ReplacementEmbedding
open BDL26TannerLocalRegularity
open BDL26QuantitativeBounds BDL26DecodingGraph BDL26CSSHamiltonian
open Semantics Semantics.Davies
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace QEC.Coding.BDL26RandomPhysicalLocality
theorem _root_.solution (S : OddScale) (n : Nat)
    (J : Vertex (state S n).presentation → E) {t : ℝ}
    (hJ : IsBoundedDensityLocalMap (state S n).presentation J t)
    (q : Physical S n) (a : CSSDaviesLocality.Axis) (ω : ℝ) :
    (BDL26CSSDaviesLocality.subsystem S n q).OperatorSupportedOnRegister
      (actualFrequency (hamiltonian S n) (BDL26CSSDaviesLocality.hamiltonian_symmetric S n)
        (BDL26CSSDaviesLocality.coupling S n q a) ω) ∧
    (∀ r ∈ region S n q, dist (J (.q r)) (J (.q q)) ≤ 2) ∧
    (∀ r ∈ region S n q, ∀ s ∈ region S n q, dist (J (.q r)) (J (.q s)) ≤ 4) ∧
    (BDL26CSSDaviesLocality.subsystem S n q).selected.card ≤ 50 :=
  ⟨BDL26CSSDaviesLocality.frequency_supported S n q a ω, region_radius S n J hJ q,
    fun r hr s hs => region_diameter S n J hJ q r s hr hs, region_card_le_fifty S n q⟩
end QEC.Coding.BDL26RandomPhysicalLocality
