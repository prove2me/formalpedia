-- Prove2me | solution 1 for LocalConsistencySubstitutionSimulatesEF.uniform_simulation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T09:28:22.020534+00:00
-- url     : https://prove2.me/submissions/ff5eda97-a090-47d7-acaa-9a33af188081

import Definitions.hex_98.hex_e7.Def_Def_LocalConsistencySubstitutionSimulatesEF
import Mathlib.Tactic.Ring

-- Source module: LocalSubstitution
namespace LocalConsistencySubstitutionSimulatesEF

theorem axiom_substitute {f : Formula} (hf : Axiom f) (m : Nat)
    (replacements : List Formula) :
    Axiom (substitute m replacements f) := by
  rcases hf with h | h
  · rcases h with ⟨a, b, rfl⟩
    exact Or.inl ⟨substitute m replacements a, substitute m replacements b, rfl⟩
  · rcases h with h | h
    · rcases h with ⟨a, b, c, rfl⟩
      exact Or.inr (Or.inl ⟨substitute m replacements a,
        substitute m replacements b, substitute m replacements c, rfl⟩)
    · rcases h with ⟨a, b, rfl⟩
      exact Or.inr (Or.inr ⟨substitute m replacements a,
        substitute m replacements b, rfl⟩)

private theorem map_get_substitute (p : List Formula) (i : Fin p.length)
    (m : Nat) (replacements : List Formula) :
    (p.map (substitute m replacements)).get
      ⟨i.val, by simp⟩ = substitute m replacements (p.get i) := by
  simp

theorem isProof_substitute {premises proof : List Formula}
    (hp : IsProof premises proof) (m : Nat) (replacements : List Formula) :
    IsProof (premises.map (substitute m replacements))
      (proof.map (substitute m replacements)) := by
  intro i
  let ip : Fin proof.length := ⟨i.val, by simpa using i.isLt⟩
  have hline := hp ip
  have hget : (proof.map (substitute m replacements)).get i =
      substitute m replacements (proof.get ip) := by
    simpa [ip] using map_get_substitute proof ip m replacements
  rcases hline with hax | hprem | ⟨j, k, hj, hk, hmp⟩
  · exact Or.inl (hget ▸ axiom_substitute hax m replacements)
  · apply Or.inr
    apply Or.inl
    have hmem : proof.get ip ∈ premises := hprem
    have hmap : substitute m replacements (proof.get ip) ∈
        premises.map (substitute m replacements) :=
      List.mem_map.mpr ⟨proof.get ip, hmem, rfl⟩
    rw [hget]
    exact hmap
  · apply Or.inr
    apply Or.inr
    refine ⟨⟨j.val, by simpa using j.isLt⟩,
      ⟨k.val, by simpa using k.isLt⟩, ?_, ?_, ?_⟩
    · simpa [ip] using hj
    · simpa [ip] using hk
    · have hgj : (proof.map (substitute m replacements)).get
          ⟨j.val, by simpa using j.isLt⟩ =
        substitute m replacements (proof.get j) := by
        simpa using map_get_substitute proof j m replacements
      have hgk : (proof.map (substitute m replacements)).get
          ⟨k.val, by simpa using k.isLt⟩ =
        substitute m replacements (proof.get k) := by
        simpa using map_get_substitute proof k m replacements
      rw [hgj, hgk, hget]
      exact congrArg (substitute m replacements) hmp

end LocalConsistencySubstitutionSimulatesEF

-- Source module: LocalProof
namespace LocalConsistencySubstitutionSimulatesEF

theorem proof_append_of_reuse {pre premises p : List Formula}
    (hpre : IsProof [] pre) (hp : IsProof premises p)
    (hreuse : ∀ f, f ∈ premises → f ∈ pre) : IsProof [] (pre ++ p) := by
  intro i
  by_cases hi : i.val < pre.length
  · have hline := hpre ⟨i.val, hi⟩
    have hget : (pre ++ p).get i = pre.get ⟨i.val, hi⟩ := by
      simp [List.get_eq_getElem, List.getElem_append, hi]
    rw [hget]
    rcases hline with hax | hmem | ⟨j, k, hj, hk, hmp⟩
    · exact Or.inl hax
    · exact False.elim (by simpa using hmem)
    · exact Or.inr (Or.inr ⟨⟨j.val, by simp; omega⟩,
        ⟨k.val, by simp; omega⟩, by simpa using hj, by simpa using hk, by
          simpa using hmp⟩)
  · have hpos : pre.length ≤ i.val := by omega
    let ip : Fin p.length := ⟨i.val - pre.length, by
      have hii : i.val < pre.length + p.length := by
        simpa [List.length_append] using i.isLt
      omega⟩
    have hidx : pre.length + ip.val = i.val := by
      simp [ip]
      omega
    have hline := hp ip
    have hget : (pre ++ p).get i = p.get ip := by
      simp [List.get_eq_getElem, List.getElem_append, ip, hpos]
    rw [hget]
    rcases hline with hax | hmem | ⟨j, k, hj, hk, hmp⟩
    · exact Or.inl hax
    · have hprior : p.get ip ∈ pre := hreuse _ hmem
      rcases List.mem_iff_getElem.mp hprior with ⟨n, hn, hprior⟩
      let jp : Fin pre.length := ⟨n, hn⟩
      have hprior' : pre.get jp = p.get ip := by
        simpa [jp, List.get_eq_getElem] using hprior
      have hbefore := hpre jp
      rw [← hprior']
      rcases hbefore with hax | hmem' | ⟨j, k, hj, hk, hmp'⟩
      · exact Or.inl hax
      · exact False.elim (by simpa using hmem')
      · have hlen : pre.length ≤ (pre ++ p).length := by simp
        exact Or.inr (Or.inr ⟨⟨j.val, by exact Nat.lt_of_lt_of_le j.isLt hlen⟩,
          ⟨k.val, by exact Nat.lt_of_lt_of_le k.isLt hlen⟩,
          Nat.lt_of_lt_of_le (Nat.lt_trans hj jp.isLt) hpos,
          Nat.lt_of_lt_of_le (Nat.lt_trans hk jp.isLt) hpos, by
            simpa [List.get_eq_getElem, List.getElem_append] using hmp'⟩)
    · apply Or.inr
      apply Or.inr
      have hjlt : pre.length + j.val < i.val := by omega
      have hklt : pre.length + k.val < i.val := by omega
      refine ⟨⟨pre.length + j.val, by simp [List.length_append]⟩,
        ⟨pre.length + k.val, by simp [List.length_append]⟩, hjlt, hklt, ?_⟩
      · have hjget : (pre ++ p).get ⟨pre.length + j.val, by simp [List.length_append]⟩ = p.get j := by
          simp [List.get_eq_getElem, List.getElem_append]
        have hkget : (pre ++ p).get ⟨pre.length + k.val, by simp [List.length_append]⟩ = p.get k := by
          simp [List.get_eq_getElem, List.getElem_append]
        rw [hjget, hkget]
        exact hmp

theorem proof_flatten (blocks : List (List Formula))
    (hblocks : ∀ block, block ∈ blocks → IsProof [] block) :
    IsProof [] blocks.flatten := by
  induction blocks with
  | nil => simp [IsProof]
  | cons block rest ih =>
      have htail : ∀ b, b ∈ rest → IsProof [] b := by
        intro b hb
        exact hblocks b (by simp [hb])
      have hblock := hblocks block (by simp)
      simpa [List.flatten] using
        (proof_append_of_reuse hblock (ih htail) (by intro f hf; cases hf))

theorem substitute_of_varsBelow {m : Nat} {f : Formula} (h : VarsBelow m f)
    (replacements : List Formula) : substitute m replacements f = f := by
  induction f with
  | var i =>
      have hi : i < m := by
        apply h i
        simp [occurrences]
      simp [substitute, hi]
  | neg a ih =>
      have ha : VarsBelow m a := by
        intro i hi
        apply h i
        simpa [occurrences] using hi
      simp [substitute, ih ha]
  | imp a b iha ihb =>
      have ha : VarsBelow m a := by
        intro i hi
        apply h i
        have : 0 < occurrences i a + occurrences i b := by omega
        simpa [occurrences] using this
      have hb : VarsBelow m b := by
        intro i hi
        apply h i
        have : 0 < occurrences i a + occurrences i b := by omega
        simpa [occurrences] using this
      simp [substitute, iha ha, ihb hb]

theorem substituted_extension {m : Nat} {definitions replacements : List Formula}
    (hlen : replacements.length = definitions.length)
    (hlocal : ∀ i : Fin definitions.length,
      ∃ proof : List Formula,
        IsProof [] proof ∧
        iff (replacements.get ⟨i.val, by omega⟩)
          (substitute m replacements (definitions.get i)) ∈ proof) :
    ∀ f, f ∈ (extensionPremises m definitions).map (substitute m replacements) →
      ∃ i : Fin definitions.length, ∃ proof : List Formula,
        f = iff (replacements.get ⟨i.val, by omega⟩)
          (substitute m replacements (definitions.get i)) ∧
        IsProof [] proof ∧ f ∈ proof := by
  intro f hf
  rcases List.mem_map.mp hf with ⟨g, hg, hfg⟩
  change g ∈ extensionPremises m definitions at hg
  unfold extensionPremises at hg
  rcases List.mem_map.mp hg with ⟨i, hi, hgi⟩
  have hsub : substitute m replacements
      (iff (.var (m + i.val)) (definitions.get i)) =
      iff (replacements.get ⟨i.val, by omega⟩)
        (substitute m replacements (definitions.get i)) := by
    simp [iff, conj, substitute, hlen]
  have hfg' : substitute m replacements
      (iff (.var (m + i.val)) (definitions.get i)) = f := by
    exact (congrArg (substitute m replacements) hgi).trans hfg
  rcases hlocal i with ⟨proof, hproof, hmember⟩
  have heq : f = iff (replacements.get ⟨i.val, by omega⟩)
      (substitute m replacements (definitions.get i)) :=
    hfg'.symm.trans hsub
  exact ⟨i, proof, heq, hproof, heq ▸ hmember⟩

end LocalConsistencySubstitutionSimulatesEF

-- Source module: LocalCost
namespace LocalConsistencySubstitutionSimulatesEF

private def formulaCharge (p : List Formula) : ℕ := (p.map formulaBits).sum

private theorem charge_cons (f : Formula) (p : List Formula) :
    formulaCharge (f :: p) = formulaBits f + formulaCharge p := rfl

private theorem charge_append (p q : List Formula) :
    formulaCharge (p ++ q) = formulaCharge p + formulaCharge q := by
  simp [formulaCharge, List.sum_append]

private theorem charge_foldl (p : List Formula) (n : ℕ) :
    p.foldl (fun k f => k + formulaBits f) n = n + formulaCharge p := by
  induction p generalizing n with
  | nil => simp [formulaCharge]
  | cons f p ih => simp only [List.foldl_cons, ih, charge_cons, Nat.add_assoc]

private theorem positive_formulaBits (f : Formula) : 1 ≤ formulaBits f := by
  cases f <;> simp only [formulaBits] <;> omega

private theorem length_le_charge (p : List Formula) : p.length ≤ formulaCharge p := by
  induction p with
  | nil => decide
  | cons f p ih =>
    have hf := positive_formulaBits f
    rw [charge_cons, List.length_cons]
    omega

private theorem charge_le_proofBits (p : List Formula) : formulaCharge p ≤ proofBits p := by
  rw [proofBits, charge_foldl, Nat.zero_add]
  omega

private theorem formulaBits_substitution (m P : ℕ) (replacements : List Formula)
    (hP : 1 ≤ P) (hsize : ∀ f ∈ replacements, formulaBits f ≤ P)
    (f : Formula) : formulaBits (substitute m replacements f) ≤ P * formulaBits f := by
  have mul_left (v : ℕ) : v ≤ P * v := by
    simpa using Nat.mul_le_mul_right v hP
  induction f with
  | var i =>
    simp only [substitute]
    split
    · exact mul_left _
    · cases he : replacements[i - m]? with
      | none => exact mul_left _
      | some g =>
        change formulaBits g ≤ P * formulaBits (Formula.var i)
        have hg := hsize g (List.mem_of_getElem? he)
        exact hg.trans (by simpa using
          Nat.mul_le_mul_left P (positive_formulaBits (Formula.var i)))
  | neg f ih =>
    simp only [substitute, formulaBits, Nat.mul_add]
    have h := mul_left 2
    omega
  | imp f g ihf ihg =>
    simp only [substitute, formulaBits, Nat.mul_add]
    have h := mul_left 2
    omega

private theorem charge_substitution (m P : ℕ) (replacements p : List Formula)
    (hP : 1 ≤ P) (hsize : ∀ f ∈ replacements, formulaBits f ≤ P) :
    formulaCharge (p.map (substitute m replacements)) ≤ P * formulaCharge p := by
  induction p with
  | nil => simp [formulaCharge]
  | cons f p ih =>
    simp only [List.map_cons, charge_cons, Nat.mul_add]
    exact Nat.add_le_add (formulaBits_substitution m P replacements hP hsize f) ih

private theorem charge_block_list {α : Type} (xs : List α) (p : α → List Formula)
    (P : ℕ) (h : ∀ x, formulaCharge (p x) ≤ P) :
    formulaCharge (xs.map p).flatten ≤ xs.length * P := by
  induction xs with
  | nil => simp [formulaCharge]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, charge_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact (Nat.add_le_add (h x) ih).trans_eq (Nat.add_comm _ _)

/-- Bound the actual formulas and binary references in the reused proof. -/
theorem proofBits_substitute_le {a m N : ℕ} {definitions replacements proof : List Formula}
    {goal : Formula} (ha : 2 ≤ N) (hsource : EFCertificate m N definitions proof goal)
    (hrepl : ∀ f ∈ replacements, formulaBits f ≤ N ^ a)
    (localProof : Fin definitions.length → List Formula)
    (hlocal : ∀ i, proofBits (localProof i) ≤ N ^ a) :
    proofBits (((List.finRange definitions.length).map localProof).flatten ++
      proof.map (substitute m replacements)) ≤ N ^ (2 * a + 20) := by
  have hcode := hsource.2.2.2.2.2
  rw [charge_foldl, Nat.zero_add] at hcode
  have hndef : definitions.length ≤ N := (length_le_charge _).trans (by omega)
  have hpcharge : formulaCharge proof ≤ N := (charge_le_proofBits _).trans (by omega)
  have hP : 1 ≤ N ^ a := Nat.one_le_pow _ _ (by omega)
  let merged := ((List.finRange definitions.length).map localProof).flatten ++
    proof.map (substitute m replacements)
  let M := N ^ (a + 1)
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hchg : formulaCharge merged ≤ 2 * M := by
    have hblocks := charge_block_list (List.finRange definitions.length) localProof (N ^ a)
      (fun i => (charge_le_proofBits _).trans (hlocal i))
    rw [List.length_finRange] at hblocks
    have hsub := charge_substitution m (N ^ a) replacements proof hP hrepl
    change formulaCharge (_ ++ _) ≤ _
    rw [charge_append]
    calc
      _ ≤ definitions.length * N ^ a + N ^ a * formulaCharge proof :=
        Nat.add_le_add hblocks hsub
      _ ≤ N * N ^ a + N ^ a * N :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hndef) (Nat.mul_le_mul_left _ hpcharge)
      _ = 2 * M := by rw [show M = N ^ a * N by simp [M, pow_succ]]; ring
  have hlen := (length_le_charge merged).trans hchg
  have hlog : Nat.log2 (merged.length + 1) + 1 ≤ 4 * M := by
    have h := Nat.log2_le_self (merged.length + 1)
    omega
  have hMul : M ≤ M ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left M hM
  have hcost : proofBits merged ≤ 82 * M ^ 2 := by
    rw [proofBits, charge_foldl, Nat.zero_add]
    have hptr := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hlen) hlog
    calc
      _ ≤ 2 * M ^ 2 + (10 * (2 * M)) * (4 * M) :=
        Nat.add_le_add (hchg.trans (Nat.mul_le_mul_left 2 hMul)) hptr
      _ = 82 * M ^ 2 := by ring
  apply hcost.trans
  have hpow : 82 ≤ N ^ 18 := (by decide : 82 ≤ (2 : ℕ) ^ 18).trans
    (Nat.pow_le_pow_left ha 18)
  rw [show 2 * a + 20 = (a + 1) * 2 + 18 by omega, pow_add, pow_mul]
  rw [Nat.mul_comm 82]
  exact Nat.mul_le_mul_left (M ^ 2) hpow

end LocalConsistencySubstitutionSimulatesEF

-- Source module: LocalMain
namespace LocalConsistencySubstitutionSimulatesEF

/-- Replay the exact substituted Frege proof, with its separately proved premises. -/
theorem local_consistency_simulation_complete : FullClaim := by
  classical
  intro a
  refine ⟨2 * a + 20, ?_⟩
  intro m N definitions replacements proof goal hN hSource hLocal
  have hlen := hLocal.1
  have hWitness : ∀ i : Fin definitions.length, ∃ p : List Formula,
      IsProof [] p ∧
      iff (replacements.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)
        (substitute m replacements (definitions.get i)) ∈ p ∧
      proofBits p ≤ N ^ a := by
    intro i
    obtain ⟨_, _, _, p, hp, hmem, hcost⟩ := hLocal.2 i
    exact ⟨p, hp, hmem, hcost⟩
  choose localProof hProof hMem hCost using hWitness
  have hRep : ∀ f ∈ replacements, formulaBits f ≤ N ^ a := by
    intro f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    let i : Fin definitions.length := ⟨j.val, by rw [← hlen]; exact j.isLt⟩
    obtain ⟨hi, _, hbits, _⟩ := hLocal.2 i
    have he : (⟨i.val, hi⟩ : Fin replacements.length) = j := Fin.ext rfl
    simpa only [he] using hbits
  let blocks := (List.finRange definitions.length).map localProof
  let established := blocks.flatten
  let p := proof.map (substitute m replacements)
  have hPrefix : IsProof [] established := by
    apply proof_flatten
    intro block hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact hProof i
  have hSub : IsProof ((extensionPremises m definitions).map (substitute m replacements)) p :=
    isProof_substitute hSource.2.2.2.2.1 m replacements
  have hPrem : ∀ f, f ∈ (extensionPremises m definitions).map (substitute m replacements) →
      f ∈ established := by
    intro f hf
    obtain ⟨i, _, he, _, _⟩ := substituted_extension (m := m) hlen
      (fun i => ⟨localProof i, hProof i, hMem i⟩) f hf
    apply List.mem_flatten.mpr
    refine ⟨localProof i, List.mem_map.mpr ⟨i, by simp, rfl⟩, ?_⟩
    rw [he]
    exact hMem i
  have hGoal : goal ∈ p := List.mem_map.mpr
    ⟨goal, hSource.2.2.2.1, substitute_of_varsBelow hSource.2.2.1 replacements⟩
  exact ⟨established ++ p, proof_append_of_reuse hPrefix hSub hPrem,
    List.mem_append.mpr (Or.inr hGoal), proofBits_substitute_le hN hSource hRep localProof hCost⟩

end LocalConsistencySubstitutionSimulatesEF

theorem solution : LocalConsistencySubstitutionSimulatesEF.FullClaim :=
  LocalConsistencySubstitutionSimulatesEF.local_consistency_simulation_complete

#print axioms solution
