-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.native_causal_transducer_answer_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:14:05.363478+00:00
-- url     : https://prove2.me/submissions/60f70052-a186-4d52-84da-faed7fed6dc6

import Theorems.hex_45.hex_52.Thm_StudentTeacher976_Adaptivity_native_query_state_transducer_certificate

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuerySensitiveCertificateConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem certificate (M : OTM) (p : Polynomial ℕ) :
    ∃ Q D U : Word → Word,
      ComputableTidilyInPolyTime Q encBits encBits ∧
      ComputableTidilyInPolyTime D encBits encBits ∧
      ComputableTidilyInPolyTime U encBits encBits ∧
      (∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
        Q (tup [x,List.replicate t true,a.take t])) ∧
      (∀ (O : Oracle) (x : Word),∃ a : Word,a.length=p.eval x.length ∧
        ∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) ∧
      ∀ (O : Oracle) (x a : Word),
        (∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) →
        D (tup [x,a])=[(M.result O x (p.eval x.length)).getD false] ∧
        U (tup [x,a])=M.output O x (p.eval x.length) := by
  obtain ⟨Q,D,U,C,hQ,hD,hU,hC,hcausal,hex,hread⟩ := native_query_state_transducer_certificate M p
  refine ⟨Q,D,U,hQ,hD,hU,fun x a t => (hcausal x a t).1,hex,?_⟩
  intro O x a hc
  have h := hread O x a (fun t ht _ => hc t ht)
  exact ⟨h.1,h.2.1⟩

end StudentTeacher976.Adaptivity.QuerySensitiveCertificateConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (M : OTM) (p : Polynomial ℕ) :
    ∃ Q D U : Word → Word,
      ComputableTidilyInPolyTime Q encBits encBits ∧
      ComputableTidilyInPolyTime D encBits encBits ∧
      ComputableTidilyInPolyTime U encBits encBits ∧
      (∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
        Q (tup [x,List.replicate t true,a.take t])) ∧
      (∀ (O : Oracle) (x : Word),∃ a : Word,a.length=p.eval x.length ∧
        ∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) ∧
      ∀ (O : Oracle) (x a : Word),
        (∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) →
        D (tup [x,a])=[(M.result O x (p.eval x.length)).getD false] ∧
        U (tup [x,a])=M.output O x (p.eval x.length) := QuerySensitiveCertificateConnection.certificate M p
end
